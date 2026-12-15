import Target
import Mathlib

open Finset
open scoped BigOperators

private theorem BD.no_small_cover {n r : ℕ} {F G : Family n}
    (hF : unionDeficitAtLeast F r 1) (hG : G ⊆ F) (hcard : G.card ≤ r)
    (hne : G.Nonempty) : ¬ covering G := by
  classical
  intro hc
  let e : G ≃ Fin G.card := G.equivFinOfCardEq rfl
  let fallback : G := ⟨hne.choose, hne.choose_spec⟩
  let pick (i : Fin r) : G :=
    if h : i.val < G.card then e.symm ⟨i, h⟩ else fallback
  have hm (i : Fin r) : (pick i : Finset (Fin n)) ∈ F := hG (pick i).property
  have hall : univ.biUnion (fun i => (pick i : Finset (Fin n))) = univ := by
    ext x
    obtain ⟨A, hA, hx⟩ := hc x
    let g : G := ⟨A, hA⟩
    have hg : (e g).val < r := lt_of_lt_of_le (e g).isLt hcard
    have hp : pick ⟨(e g).val, hg⟩ = g := by
      dsimp [pick]
      simp only [ite_eq_left (e g).isLt, e.symm_apply_apply]
    apply iff_of_true ?_ (mem_univ _)
    apply mem_biUnion.mpr
    exact ⟨⟨(e g).val, hg⟩, mem_univ _, by simpa [hp, g] using hx⟩
  have hcontra := hF (fun i => (pick i : Finset (Fin n))) hm
  rw [hall, card_univ, Fintype.card_fin] at hcontra
  omega

private theorem BD.strict_arity {n r : ℕ} {F : Family n}
    (hn : 1 ≤ n) (hc : covering F) (hF : unionDeficitAtLeast F r 1) : r < n := by
  classical
  by_contra! hnr
  choose pick hmem hpick using hc
  let G := (univ : Finset (Fin n)).image pick
  have hG : G ⊆ F := by
    intro A hA
    obtain ⟨x, _, rfl⟩ := mem_image.mp hA
    exact hmem x
  have hcard : G.card ≤ r := by
    calc
      G.card ≤ (univ : Finset (Fin n)).card := card_image_le
      _ ≤ r := by simpa using hnr
  have hne : G.Nonempty := ⟨pick ⟨0, hn⟩, mem_image_of_mem _ (mem_univ _)⟩
  have hcover : covering G := fun x => ⟨pick x, mem_image_of_mem _ (mem_univ _), hpick x⟩
  exact BD.no_small_cover hF hG hcard hne hcover

private theorem BD.card_member_bound {n r : ℕ} {F : Family n}
    (hn : 1 ≤ n) (hc : covering F) (hF : unionDeficitAtLeast F r 1)
    {A : Finset (Fin n)} (hA : A ∈ F) : A.card ≤ n - r := by
  classical
  have hr := BD.strict_arity hn hc hF
  by_contra! hlarge
  choose pick hmem hpick using hc
  let G := insert A ((univ \ A).image pick)
  have hG : G ⊆ F := by
    intro B hB
    rcases mem_insert.mp hB with rfl | hB
    · exact hA
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hB
      exact hmem x
  have hcard : G.card ≤ r := by
    have hsize : (univ \ A).card = n - A.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hurd : G.card ≤ (univ \ A).card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
    have hAn : A.card ≤ n := Finset.card_le_univ A |>.trans_eq (Fintype.card_fin n)
    omega
  have hne : G.Nonempty := ⟨A, mem_insert_self _ _⟩
  have hcover : covering G := by
    intro x
    by_cases hx : x ∈ A
    · exact ⟨A, mem_insert_self _ _, hx⟩
    · exact ⟨pick x, mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _, hx⟩)),
        hpick x⟩
  exact BD.no_small_cover hF hG hcard hne hcover

private theorem BD.near_full_arity {n r : ℕ} {F : Family n}
    (hn : 1 ≤ n) (hnear : n ≤ r + 1) (hc : covering F) (hF : unionDeficitAtLeast F r 1) :
    2 ^ (r + 1) * F.card ≤ (r + 2) * 2 ^ n := by
  classical
  have hdim : n = r + 1 := by have := BD.strict_arity hn hc hF; omega
  have hf : F ⊆ insert ∅ ((univ : Finset (Fin n)).image fun x => ({x} : Finset (Fin n))) := by
    intro A hA
    have hsize := BD.card_member_bound hn hc hF hA
    have hone : A.card ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos A.card with hzero | hpos
    · have hnil := Finset.card_eq_zero.mp hzero
      simp [hnil]
    · have hsingle : A.card = 1 := by omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hsingle
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ x))
  have htotal : F.card ≤ n + 1 := by
    calc
      F.card ≤ (insert ∅ ((univ : Finset (Fin n)).image fun x => ({x} : Finset (Fin n)))).card :=
        card_le_card hf
      _ ≤ n + 1 := (card_insert_le _ _).trans
        (Nat.add_le_add_right (card_image_le.trans (by simp)) 1)
  have hF' : F.card ≤ r + 2 := by omega
  calc
    2 ^ (r + 1) * F.card ≤ 2 ^ (r + 1) * (r + 2) :=
      Nat.mul_le_mul_left _ hF'
    _ = (r + 2) * 2 ^ n := by rw [← hdim, Nat.mul_comm]

private theorem BD.two_arity {n : ℕ} {F : Family n}
    (hF : unionDeficitAtLeast F 2 1) : 2 ^ (2 + 1) * F.card ≤ (2 + 2) * 2 ^ n := by
  classical
  let complements := F.image (fun A => Aᶜ)
  have hseparate : Disjoint F complements := by
    rw [disjoint_left]
    intro B hB hImage
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hImage
    let picked : Fin 2 → Finset (Fin n) := ![A, Aᶜ]
    have hpick (i : Fin 2) : picked i ∈ F := by
      fin_cases i
      · exact hA
      · exact hB
    have hall : univ.biUnion picked = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x ∈ A
      · exact mem_biUnion.mpr ⟨0, mem_univ _, hx⟩
      · exact mem_biUnion.mpr ⟨1, mem_univ _, by simpa [picked] using hx⟩
    have hcontra := hF picked hpick
    rw [hall, card_univ, Fintype.card_fin] at hcontra
    omega
  have hcompl : complements.card = F.card := card_image_of_injective _ compl_injective
  have hcount : (F ∪ complements).card ≤ ((univ : Finset (Fin n)).powerset).card :=
    card_le_card fun _ _ => mem_powerset.mpr (subset_univ _)
  rw [card_union_of_disjoint hseparate, hcompl, card_powerset, card_univ, Fintype.card_fin] at hcount
  omega

private def BD.Downward {n : ℕ} (F : Family n) : Prop :=
  ∀ ⦃A⦄, A ∈ F → ∀ ⦃B⦄, B ⊆ A → B ∈ F

private theorem BD.closure {n r : ℕ} {F : Family n} (hc : covering F)
    (hr : unionDeficitAtLeast F r 1) :
    ∃ G : Family n, F ⊆ G ∧ covering G ∧ unionDeficitAtLeast G r 1 ∧ BD.Downward G := by
  classical
  let G : Family n := F.biUnion Finset.powerset
  have hmem (A : Finset (Fin n)) : A ∈ G ↔ ∃ B ∈ F, A ⊆ B := by simp [G]
  have hFG : F ⊆ G := fun A hA => (hmem A).mpr ⟨A, hA, Subset.rfl⟩
  refine ⟨G, hFG, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨A, hA, hx⟩ := hc x
    exact ⟨A, hFG hA, hx⟩
  · intro a ha
    choose b hb hab using fun i => (hmem (a i)).mp (ha i)
    have hs : univ.biUnion a ⊆ univ.biUnion b := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i, hi, hab i hxi⟩
    exact (Nat.add_le_add_right (card_le_card hs) 1).trans (hr b hb)
  · intro A hA B hBA
    obtain ⟨C, hC, hAC⟩ := (hmem A).mp hA
    exact (hmem B).mpr ⟨C, hC, hBA.trans hAC⟩

private def BD.without {n : ℕ} (F : Family n) (a : Fin n) : Family n :=
  F.filter (fun A => a ∉ A)

private def BD.withPoint {n : ℕ} (F : Family n) (a : Fin n) : Family n :=
  (F.filter (fun A => a ∈ A)).image (fun A => A.erase a)

private theorem BD.mem_without {n : ℕ} {F : Family n} {a : Fin n} {A : Finset (Fin n)} :
    A ∈ BD.without F a ↔ A ∈ F ∧ a ∉ A := mem_filter

private theorem BD.mem_withPoint {n : ℕ} {F : Family n} {a : Fin n} {A : Finset (Fin n)} :
    A ∈ BD.withPoint F a ↔ insert a A ∈ F ∧ a ∉ A := by
  constructor
  · intro h
    obtain ⟨B, hB, rfl⟩ := mem_image.mp h
    have hBF := mem_filter.mp hB
    exact ⟨by simpa [insert_erase hBF.2] using hBF.1, notMem_erase _ _⟩
  · rintro ⟨hF, ha⟩
    exact mem_image.mpr
      ⟨insert a A, mem_filter.mpr ⟨hF, mem_insert_self _ _⟩, erase_insert ha⟩

private theorem BD.card_split {n : ℕ} (F : Family n) (a : Fin n) :
    F.card = (BD.without F a).card + (BD.withPoint F a).card := by
  rw [BD.withPoint, BD.without, card_image_of_injOn]
  · simpa [Nat.add_comm] using (card_filter_add_card_filter_not (s := F) (fun A => a ∈ A)).symm
  · intro x hx y hy hxy
    exact erase_injOn' a (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy

private def BD.traceEmpty {n : ℕ} (F : Family n) (a b : Fin n) : Family n :=
  BD.without (BD.without F a) b

private def BD.traceLeft {n : ℕ} (F : Family n) (a b : Fin n) : Family n :=
  BD.without (BD.withPoint F a) b

private def BD.traceRight {n : ℕ} (F : Family n) (a b : Fin n) : Family n :=
  BD.withPoint (BD.without F a) b

private def BD.traceBoth {n : ℕ} (F : Family n) (a b : Fin n) : Family n :=
  BD.withPoint (BD.withPoint F a) b

private def BD.tracesMissingBoth {n : ℕ} (F : Family n) (a b : Fin n) : Family n :=
  BD.traceEmpty F a b \ (BD.traceLeft F a b ∪ BD.traceRight F a b)

private def BD.tracesWithEither {n : ℕ} (F : Family n) (a b : Fin n) : Family n :=
  (BD.traceLeft F a b ∩ BD.traceRight F a b) \ BD.traceBoth F a b

private theorem BD.mem_empty {n : ℕ} {F : Family n} {a b : Fin n} {A : Finset (Fin n)} :
    A ∈ BD.traceEmpty F a b ↔ A ∈ F ∧ a ∉ A ∧ b ∉ A := by
  simp only [BD.traceEmpty, BD.mem_without, and_assoc]

private theorem BD.mem_left {n : ℕ} {F : Family n} {a b : Fin n} {A : Finset (Fin n)} :
    A ∈ BD.traceLeft F a b ↔ insert a A ∈ F ∧ a ∉ A ∧ b ∉ A := by
  simp only [BD.traceLeft, BD.mem_without, BD.mem_withPoint, and_assoc]

private theorem BD.mem_right {n : ℕ} {F : Family n} {a b : Fin n} {A : Finset (Fin n)}
    (hab : a ≠ b) :
    A ∈ BD.traceRight F a b ↔ insert b A ∈ F ∧ a ∉ A ∧ b ∉ A := by
  simp [BD.traceRight, BD.mem_without, BD.mem_withPoint, hab, and_assoc]

private theorem BD.mem_both {n : ℕ} {F : Family n} {a b : Fin n} {A : Finset (Fin n)}
    (hab : a ≠ b) :
    A ∈ BD.traceBoth F a b ↔ insert a (insert b A) ∈ F ∧ a ∉ A ∧ b ∉ A := by
  simp [BD.traceBoth, BD.mem_withPoint, hab, and_assoc]

private theorem BD.trace_count {n : ℕ} {F : Family n} {a b : Fin n}
    (hF : BD.Downward F) (hab : a ≠ b) :
    F.card + (BD.tracesMissingBoth F a b).card =
      2 * ((BD.traceEmpty F a b).card + (BD.traceBoth F a b).card) +
        (BD.tracesWithEither F a b).card := by
  classical
  let E := BD.traceEmpty F a b
  let L := BD.traceLeft F a b
  let R := BD.traceRight F a b
  let B := BD.traceBoth F a b
  have hall : F.card = E.card + R.card + (L.card + B.card) := by
    rw [BD.card_split F a, BD.card_split (BD.without F a) b,
      BD.card_split (BD.withPoint F a) b]
    rfl
  have hsubset : L ∪ R ⊆ E := by
    intro A hA
    rcases mem_union.mp hA with hl | hr
    · obtain ⟨hm, ha, hb⟩ := BD.mem_left.mp hl
      exact BD.mem_empty.mpr ⟨hF hm (subset_insert _ _), ha, hb⟩
    · obtain ⟨hm, ha, hb⟩ := (BD.mem_right hab).mp hr
      exact BD.mem_empty.mpr ⟨hF hm (subset_insert _ _), ha, hb⟩
  have hboth : B ⊆ L ∩ R := by
    intro A hA
    obtain ⟨hm, ha, hb⟩ := (BD.mem_both hab).mp hA
    apply mem_inter.mpr
    refine ⟨BD.mem_left.mpr ⟨hF hm ?_, ha, hb⟩,
      (BD.mem_right hab).mpr ⟨hF hm (subset_insert _ _), ha, hb⟩⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_of_mem hx)
  have hD : (BD.tracesMissingBoth F a b).card + (L ∪ R).card = E.card := by
    change (E \ (L ∪ R)).card + (L ∪ R).card = E.card
    rw [card_sdiff, inter_eq_left.mpr hsubset, Nat.sub_add_cancel (card_le_card hsubset)]
  have hC : (BD.tracesWithEither F a b).card + B.card = (L ∩ R).card := by
    change ((L ∩ R) \ B).card + B.card = (L ∩ R).card
    rw [card_sdiff, inter_eq_left.mpr hboth, Nat.sub_add_cancel (card_le_card hboth)]
  have hU := card_union_add_card_inter L R
  change F.card + (BD.tracesMissingBoth F a b).card =
    2 * (E.card + B.card) + (BD.tracesWithEither F a b).card
  omega

-- The first compression deletes one coordinate and preserves the arity.
private theorem BD.compress_first {n r : ℕ} {F : Family n} {a b : Fin n}
    (hF : BD.Downward F) (cover : covering F) (hUnion : unionDeficitAtLeast F r 1)
    (hab : a ≠ b) (hPair : ({a, b} : Finset (Fin n)) ∈ F)
    (hCounts : (BD.tracesWithEither F a b).card ≤ (BD.tracesMissingBoth F a b).card) :
    ∃ G : Family n, F.card ≤ 2 * G.card ∧
      (∀ A ∈ G, a ∉ A) ∧
      (∀ x : Fin n, x ≠ a → ∃ A ∈ G, x ∈ A) ∧
      ∀ f : Fin r → Finset (Fin n), (∀ i, f i ∈ G) →
        ∃ x : Fin n, x ≠ a ∧ x ∉ univ.biUnion f := by
  classical
  let E := BD.traceEmpty F a b
  let B := BD.traceBoth F a b
  let G := E ∪ B.image (insert b)
  have hcardB : (B.image (insert b)).card = B.card := by
    apply card_image_of_injOn
    intro A hA C hC heq
    have hnA := ((BD.mem_both hab).mp hA).2.2
    have hnC := ((BD.mem_both hab).mp hC).2.2
    have herase := congrArg (fun S : Finset (Fin n) => S.erase b) heq
    rwa [erase_insert hnA, erase_insert hnC] at herase
  have hdisjoint : Disjoint E (B.image (insert b)) := by
    rw [disjoint_left]
    intro A hA himage
    obtain ⟨S, _, rfl⟩ := mem_image.mp himage
    exact (BD.mem_empty.mp hA).2.2 (mem_insert_self _ _)
  have hG : G.card = E.card + B.card := by
    simp only [G, card_union_of_disjoint hdisjoint, hcardB]
  have hcard := BD.trace_count hF hab
  have hGcount : F.card ≤ 2 * G.card := by
    rw [hG]
    change _ = 2 * (E.card + B.card) + _ at hcard
    omega
  refine ⟨G, hGcount, ?_, ?_, ?_⟩
  · intro A hA
    rcases mem_union.mp hA with hE | himage
    · exact (BD.mem_empty.mp hE).2.1
    · obtain ⟨S, hS, rfl⟩ := mem_image.mp himage
      simpa only [mem_insert, ne_eq, hab, false_or] using ((BD.mem_both hab).mp hS).2.1
  · intro x hxa
    by_cases hxb : x = b
    · subst x
      have hz : ∅ ∈ B := (BD.mem_both hab).mpr (by simpa using hPair)
      exact ⟨insert b ∅, mem_union_right _ (mem_image_of_mem _ hz), mem_insert_self _ _⟩
    · obtain ⟨A, hA, hxA⟩ := cover x
      let S := (A.erase a).erase b
      have hs : S ∈ E :=
        BD.mem_empty.mpr ⟨hF hA ((erase_subset _ _).trans (erase_subset _ _)),
          fun h => notMem_erase _ _ (mem_of_mem_erase h), notMem_erase _ _⟩
      exact ⟨S, mem_union_left _ hs, mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, hxA⟩⟩⟩
  · intro f hf
    by_contra! hfull
    let lift (i : Fin r) := if b ∈ f i then insert a (f i) else f i
    have hlift (i : Fin r) : lift i ∈ F := by
      rcases mem_union.mp (hf i) with hE | himage
      · have h := BD.mem_empty.mp hE
        simpa [lift, h.2.2] using h.1
      · obtain ⟨S, hS, hSi⟩ := mem_image.mp himage
        have hb : b ∈ f i := hSi ▸ mem_insert_self _ _
        simpa [lift, hb, ← hSi] using ((BD.mem_both hab).mp hS).1
    have hsub (i : Fin r) : f i ⊆ lift i := by
      unfold lift
      split
      · exact subset_insert _ _
      · exact Subset.rfl
    have hall : univ.biUnion lift = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hxa : x = a
      · subst x
        obtain ⟨i, hi, hb⟩ := mem_biUnion.mp (hfull b hab.symm)
        exact mem_biUnion.mpr ⟨i, hi, by simp [lift, hb]⟩
      · obtain ⟨i, hi, hx⟩ := mem_biUnion.mp (hfull x hxa)
        exact mem_biUnion.mpr ⟨i, hi, hsub i hx⟩
    have hd := hUnion lift hlift
    rw [hall, card_univ, Fintype.card_fin] at hd
    omega

private theorem BD.remove_coordinate {n r : ℕ} (a : Fin (n + 1)) (F : Family (n + 1))
    (ha : ∀ A ∈ F, a ∉ A)
    (hc : ∀ x : Fin (n + 1), x ≠ a → ∃ A ∈ F, x ∈ A)
    (hu : ∀ f : Fin r → Finset (Fin (n + 1)), (∀ i, f i ∈ F) →
      ∃ x : Fin (n + 1), x ≠ a ∧ x ∉ univ.biUnion f) :
    ∃ G : Family n, G.card = F.card ∧ covering G ∧ unionDeficitAtLeast G r 1 := by
  classical
  let e := a.succAboveEmb
  let shrink (A : Finset (Fin (n + 1))) := A.preimage e e.injective.injOn
  let G := F.image shrink
  have restore {A : Finset (Fin (n + 1))} (hA : A ∈ F) : (shrink A).map e = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact mem_preimage.mp hy
    · intro hx
      have hxa : x ≠ a := fun he => ha A hA (he ▸ hx)
      obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hxa
      exact mem_map_of_mem e (mem_preimage.mpr hx)
  refine ⟨G, ?_, ?_, ?_⟩
  · apply card_image_of_injOn
    intro A hA B hB heq
    rw [← restore hA, ← restore hB, heq]
  · intro x
    obtain ⟨A, hA, hx⟩ := hc (e x) (Fin.succAbove_ne a x)
    exact ⟨shrink A, mem_image_of_mem _ hA, mem_preimage.mpr hx⟩
  · intro f hf
    choose A hA hEq using fun i => mem_image.mp (hf i)
    obtain ⟨x, hxa, hx⟩ := hu A hA
    obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hxa
    have hMissing : y ∉ univ.biUnion f := by
      intro hy
      obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
      rw [← hEq] at hyi
      exact hx (mem_biUnion.mpr ⟨i, hi, mem_preimage.mp hyi⟩)
    have hne : univ.biUnion f ≠ (univ : Finset (Fin n)) := by
      intro h
      exact hMissing (h.symm ▸ mem_univ y)
    have hcard := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hne⟩)
    rw [card_univ, Fintype.card_fin] at hcard
    omega

private theorem BD.maximal_family {n r : ℕ} {F : Family n}
    (hC : covering F) (hU : unionDeficitAtLeast F r 1) :
    ∃ H : Family n, F.card ≤ H.card ∧ covering H ∧ unionDeficitAtLeast H r 1 ∧
      BD.Downward H ∧
      ∀ G : Family n, covering G → unionDeficitAtLeast G r 1 → G.card ≤ H.card := by
  classical
  let candidates := (univ : Finset (Family n)).filter
    fun G => covering G ∧ unionDeficitAtLeast G r 1
  have hmem (G : Family n) : G ∈ candidates ↔ covering G ∧ unionDeficitAtLeast G r 1 := by
    simp [candidates]
  obtain ⟨H, hH, hmax⟩ :=
    exists_max_image candidates Finset.card ⟨F, (hmem F).mpr ⟨hC, hU⟩⟩
  obtain ⟨hHC, hHU⟩ := (hmem H).mp hH
  obtain ⟨G, hHG, hGC, hGU, hGD⟩ := BD.closure hHC hHU
  have hSame := eq_of_subset_of_card_le hHG (hmax G ((hmem G).mpr ⟨hGC, hGU⟩))
  exact ⟨H, hmax F ((hmem F).mpr ⟨hC, hU⟩), hHC, hHU, hSame.symm ▸ hGD,
    fun G hc hu => hmax G ((hmem G).mpr ⟨hc, hu⟩)⟩

private theorem BD.exists_pair_of_large {n r : ℕ} {F : Family n}
    (hF : BD.Downward F) (hr : r + 1 ≤ n)
    (hbig : (r + 2) * 2 ^ n < 2 ^ (r + 1) * F.card) :
    ∃ a b : Fin n, a ≠ b ∧ ({a, b} : Finset (Fin n)) ∈ F := by
  classical
  by_contra! hpair
  have hsmall (A : Finset (Fin n)) (hA : A ∈ F) : A.card ≤ 1 := by
    by_contra! hlt
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hlt
    apply hpair a b hab
    apply hF hA
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsubset : F ⊆ insert ∅ ((univ : Finset (Fin n)).image fun x => ({x} : Finset (Fin n))) := by
    intro A hA
    have hp := hsmall A hA
    rcases Nat.eq_zero_or_pos A.card with hzero | hpos
    · simp [Finset.card_eq_zero.mp hzero]
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ x))
  have hc : F.card ≤ n + 1 := by
    calc
      F.card ≤ (insert ∅ ((univ : Finset (Fin n)).image fun x => ({x} : Finset (Fin n)))).card :=
        card_le_card hsubset
      _ ≤ n + 1 := (card_insert_le _ _).trans
        (Nat.add_le_add_right (card_image_le.trans (by simp)) 1)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hr
  have hextra : r + 2 + j ≤ (r + 2) * 2^j := by
    clear hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← Nat.mul_assoc]
      have hp : 1 ≤ (r + 2) * 2 ^ j := Nat.succ_le_of_lt (by positivity)
      omega
  have hnn : n + 1 = r + 2 + j := by omega
  have hpow : 2 ^ n = 2 ^ (r + 1) * 2 ^ j := by rw [hj, pow_add]
  have habs : 2 ^ (r + 1) * F.card ≤ (r + 2) * 2 ^ n := by
    calc
      _ ≤ 2 ^ (r + 1) * ((r + 2) * 2 ^ j) := by gcongr; omega
      _ = _ := by rw [hpow]; ring
  omega

private def BD.Covers {n : ℕ} (F : Family n) (x : Fin n) : Prop :=
  ∃ A ∈ F, x ∈ A

-- The second compression forces a cover with one filled trace and singleton sets.
private theorem BD.compress_second {n r : ℕ} {F : Family n} {a b : Fin n}
    (hF : BD.Downward F) (hC : covering F) (hU : unionDeficitAtLeast F r 1)
    (hMax : ∀ G : Family n, covering G → unionDeficitAtLeast G r 1 → G.card ≤ F.card)
    (hab : a ≠ b) (hPair : ({a, b} : Finset (Fin n)) ∈ F)
    (hCounts : (BD.tracesMissingBoth F a b).card < (BD.tracesWithEither F a b).card) :
    ∃ T : Finset (Fin n), T.card + 1 = r ∧ a ∉ T ∧ b ∉ T ∧
      ∃ S ∈ BD.tracesWithEither F a b, S = univ \ (insert a (insert b T)) := by
  classical
  let B := BD.tracesWithEither F a b
  let D := BD.tracesMissingBoth F a b
  let X := B.image (fun U => insert a (insert b U))
  let M := (F \ D) ∪ X
  let T := (univ : Finset (Fin n)).filter (fun x => ¬ BD.Covers M x)
  let singles : Family n := T.image (fun x => {x})
  let K := M ∪ singles
  have hD : D ⊆ F := fun A hA => (BD.mem_empty.mp (mem_sdiff.mp hA).1).1
  have avail {S : Finset (Fin n)} (hS : S ∈ B) :
      insert a S ∈ F ∧ insert b S ∈ F ∧ a ∉ S ∧ b ∉ S ∧
        insert a (insert b S) ∉ F := by
    obtain ⟨hBoth, hnot⟩ := mem_sdiff.mp hS
    obtain ⟨hL, hR⟩ := mem_inter.mp hBoth
    obtain ⟨hl, ha, hb⟩ := BD.mem_left.mp hL
    obtain ⟨hr, _, _⟩ := (BD.mem_right hab).mp hR
    exact ⟨hl, hr, ha, hb, fun h => hnot ((BD.mem_both hab).mpr ⟨h, ha, hb⟩)⟩
  have hX : Disjoint (F \ D) X := by
    rw [disjoint_left]
    intro A hA hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    exact (avail hS).2.2.2.2 (mem_sdiff.mp hA).1
  have hXcard : X.card = B.card := by
    apply card_image_of_injOn
    intro S hS R hR hSR
    have hs := avail hS
    have hr := avail hR
    have heq := congrArg (fun U : Finset (Fin n) => (U.erase a).erase b) hSR
    simpa only [erase_insert (fun h => (mem_insert.mp h).elim hab hs.2.2.1),
      erase_insert (fun h => (mem_insert.mp h).elim hab hr.2.2.1),
      erase_insert hs.2.2.2.1, erase_insert hr.2.2.2.1] using heq
  have hSize : F.card < K.card := by
    have hm : M.card ≤ K.card := card_le_card (subset_union_left)
    have hs : (F \ D).card + D.card = F.card := by
      rw [card_sdiff, inter_eq_left.mpr hD, Nat.sub_add_cancel (card_le_card hD)]
    have he : M.card = (F \ D).card + B.card := by
      rw [show M = (F \ D) ∪ X from rfl, card_union_of_disjoint hX, hXcard]
    change D.card < B.card at hCounts
    omega
  have hK : covering K := by
    intro x
    by_cases hx : BD.Covers M x
    · obtain ⟨A, hA, hxA⟩ := hx
      exact ⟨A, mem_union_left _ hA, hxA⟩
    · have ht : x ∈ T := mem_filter.mpr ⟨mem_univ _, hx⟩
      exact ⟨{x}, mem_union_right _ (mem_image_of_mem _ ht), mem_singleton_self _⟩
  have hFail : ¬ unionDeficitAtLeast K r 1 :=
    fun h => (not_le_of_gt hSize) (hMax K hK h)
  unfold unionDeficitAtLeast at hFail
  push Not at hFail
  obtain ⟨f, hf, hfull⟩ := hFail
  have hall : univ.biUnion f = (univ : Finset (Fin n)) := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, Fintype.card_fin]
    omega
  have hpM : ({a, b} : Finset (Fin n)) ∈ M := by
    apply mem_union_left
    refine mem_sdiff.mpr ⟨hPair, ?_⟩
    intro h
    exact (BD.mem_empty.mp (mem_sdiff.mp h).1).2.1 (mem_insert_self _ _)
  have haT : a ∉ T := fun ht =>
    (mem_filter.mp ht).2 ⟨{a,b}, hpM, mem_insert_self _ _⟩
  have hbT : b ∉ T := fun ht =>
    (mem_filter.mp ht).2 ⟨{a,b}, hpM, mem_insert_of_mem (mem_singleton_self _)⟩
  have hSingles : singles ⊆ F := by
    intro A hA
    obtain ⟨x, _, rfl⟩ := mem_image.mp hA
    obtain ⟨C, hC', hx⟩ := hC x
    exact hF hC' (singleton_subset_iff.mpr hx)
  have hXorF {A : Finset (Fin n)} (hA : A ∈ K) : A ∈ X ∨ A ∈ F := by
    rcases mem_union.mp hA with hM | hS
    · rcases mem_union.mp hM with hFD | hX'
      · exact Or.inr (mem_sdiff.mp hFD).1
      · exact Or.inl hX'
    · exact Or.inr (hSingles hS)
  have hOutside : ∃ i : Fin r, f i ∈ X := by
    by_contra! hNo
    have ht := hU f fun i => (hXorF (hf i)).resolve_left (hNo i)
    rw [hall, card_univ, Fintype.card_fin] at ht
    omega
  obtain ⟨i, hi⟩ := hOutside
  obtain ⟨S, hs, hSi⟩ := mem_image.mp hi
  have hsa := avail hs
  have hTrest {x : Fin n} (hx : x ∈ T) : x ∉ S := by
    intro h
    exact (mem_filter.mp hx).2 ⟨f i, mem_union_right _ hi,
      hSi ▸ mem_insert_of_mem (mem_insert_of_mem h)⟩
  have hOriginalWithoutSpecials (j : Fin r) :
      ∃ C ∈ F, (∀ x, x ≠ a → x ≠ b → x ∈ f j → x ∈ C) := by
    rcases hXorF (hf j) with hX' | hF'
    · obtain ⟨U, hU, hEq⟩ := mem_image.mp hX'
      refine ⟨insert a U, (avail hU).1, ?_⟩
      intro x ha hb hx
      rw [← hEq, mem_insert, mem_insert] at hx
      exact mem_insert_of_mem ((hx.resolve_left ha).resolve_left hb)
    · exact ⟨f j, hF', fun _ _ _ hx => hx⟩
  choose restore hRestore hContains using hOriginalWithoutSpecials
  have hCannotRestore (g : Fin r → Finset (Fin n)) (hg : ∀ j, g j ∈ F)
      (hout : ∀ j x, x ≠ a → x ≠ b → x ∈ f j → x ∈ g j)
      (ha : ∃ j, a ∈ g j) (hb : ∃ j, b ∈ g j) : False := by
    have finish : univ.biUnion g = (univ : Finset (Fin n)) := by
      apply eq_univ_of_forall
      intro x
      by_cases hxa : x = a
      · subst x
        obtain ⟨j, hj⟩ := ha
        exact mem_biUnion.mpr ⟨j, mem_univ _, hj⟩
      by_cases hxb : x = b
      · subst x
        obtain ⟨j, hj⟩ := hb
        exact mem_biUnion.mpr ⟨j, mem_univ _, hj⟩
      obtain ⟨j, hj, hx⟩ := mem_biUnion.mp (hall.symm ▸ mem_univ x)
      exact mem_biUnion.mpr ⟨j, hj, hout j x hxa hxb hx⟩
    have ht := hU g hg
    rw [finish, card_univ, Fintype.card_fin] at ht
    omega
  have hOne (j : Fin r) (hjM : f j ∈ M) :
      ∃ C ∈ F, (a ∈ C ∨ b ∈ C) ∧
        (∀ x, x ≠ a → x ≠ b → x ∈ f j → x ∈ C) := by
    rcases mem_union.mp hjM with hOld | hNew
    · obtain ⟨hOldF, hOldD⟩ := mem_sdiff.mp hOld
      by_cases hSpecial : a ∈ f j ∨ b ∈ f j
      · exact ⟨f j, hOldF, hSpecial, fun _ _ _ h => h⟩
      · push Not at hSpecial
        have hE := BD.mem_empty.mpr ⟨hOldF, hSpecial.1, hSpecial.2⟩
        have hLR : f j ∈ BD.traceLeft F a b ∪ BD.traceRight F a b :=
          Classical.byContradiction fun hn => hOldD (mem_sdiff.mpr ⟨hE, hn⟩)
        rcases mem_union.mp hLR with hL | hR
        · exact ⟨insert a (f j), (BD.mem_left.mp hL).1,
            Or.inl (mem_insert_self _ _), fun _ _ _ hx => mem_insert_of_mem hx⟩
        · exact ⟨insert b (f j), ((BD.mem_right hab).mp hR).1,
            Or.inr (mem_insert_self _ _), fun _ _ _ hx => mem_insert_of_mem hx⟩
    · obtain ⟨U, hU, hEq⟩ := mem_image.mp hNew
      refine ⟨insert a U, (avail hU).1, Or.inl (mem_insert_self _ _), ?_⟩
      intro x ha hb hx
      rw [← hEq, mem_insert, mem_insert] at hx
      exact mem_insert_of_mem ((hx.resolve_left ha).resolve_left hb)
  have hOnly (j : Fin r) (hjM : f j ∈ M) : j = i := by
    by_contra hji
    obtain ⟨C, hCF, hCpair, hCext⟩ := hOne j hjM
    let U : Finset (Fin n) := if a ∈ C then insert b S else insert a S
    let g (k : Fin r) := if k = i then U else if k = j then C else restore k
    have hiEq : g i = U := by simp [g]
    have hjEq : g j = C := by simp [g, hji]
    have hUin : U ∈ F := by
      unfold U
      split
      · exact hsa.2.1
      · exact hsa.1
    have hg (k : Fin r) : g k ∈ F := by
      unfold g
      split
      · exact hUin
      · split
        · exact hCF
        · exact hRestore k
    have hout (k : Fin r) (x : Fin n) (ha : x ≠ a) (hb : x ≠ b)
        (hx : x ∈ f k) : x ∈ g k := by
      unfold g
      split
      · rename_i hk
        subst k
        rw [← hSi, mem_insert, mem_insert] at hx
        have hxS := (hx.resolve_left ha).resolve_left hb
        unfold U
        split <;> exact mem_insert_of_mem hxS
      · split
        · rename_i hk
          subst k
          exact hCext x ha hb hx
        · exact hContains k x ha hb hx
    by_cases ha : a ∈ C
    · exact hCannotRestore g hg hout ⟨j, hjEq.symm ▸ ha⟩
        ⟨i, by simp [hiEq, U, ha]⟩
    · have hb := hCpair.resolve_left ha
      exact hCannotRestore g hg hout ⟨i, by simp [hiEq, U, ha]⟩ ⟨j, hjEq.symm ▸ hb⟩
  have hElse (j : Fin r) (hji : j ≠ i) : f j ∈ singles :=
    (mem_union.mp (hf j)).resolve_left (fun h => hji (hOnly j h))
  have hSeq : S = univ \ (insert a (insert b T)) := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_insert]
    constructor
    · intro hx hdist
      rcases hdist with rfl | rfl | hxT
      · exact hsa.2.2.1 hx
      · exact hsa.2.2.2.1 hx
      · exact hTrest hxT hx
    · intro hx
      have hxa : x ≠ a := fun e => hx (Or.inl e)
      have hxb : x ≠ b := fun e => hx (Or.inr (Or.inl e))
      have hxt : x ∉ T := fun h => hx (Or.inr (Or.inr h))
      obtain ⟨j, _, hxf⟩ := mem_biUnion.mp (hall.symm ▸ mem_univ x)
      by_cases hji : j = i
      · subst j
        rw [← hSi, mem_insert, mem_insert] at hxf
        exact (hxf.resolve_left hxa).resolve_left hxb
      · obtain ⟨y, hyT, hy⟩ := mem_image.mp (hElse j hji)
        rw [← hy, mem_singleton] at hxf
        exact (hxt (hxf.symm ▸ hyT)).elim
  have hSinglesCard : singles.card = T.card := by
    apply card_image_of_injective
    exact singleton_injective
  have hUpper : T.card + 1 ≤ r := by
    have hSub : singles ⊆ (univ.erase i : Finset (Fin r)).image f := by
      intro A hA
      obtain ⟨x, hxT, rfl⟩ := mem_image.mp hA
      obtain ⟨j, _, hxj⟩ := mem_biUnion.mp (hall.symm ▸ mem_univ x)
      have hj : ¬ f j ∈ M := fun h => (mem_filter.mp hxT).2 ⟨f j, h, hxj⟩
      have hji : j ≠ i := fun he => hj (he.symm ▸ mem_union_right _ hi)
      obtain ⟨y, _, hy⟩ := mem_image.mp (hElse j hji)
      rw [← hy, mem_singleton] at hxj
      exact mem_image.mpr ⟨j, mem_erase.mpr ⟨hji, mem_univ _⟩, by simpa [hxj] using hy.symm⟩
    have hle := (card_le_card hSub).trans card_image_le
    rw [hSinglesCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hle
    have hr : 0 < r := Nat.zero_lt_of_lt i.isLt
    omega
  have hLower : r ≤ T.card + 1 := by
    by_contra! ht
    let G := insert (insert a S) (insert (insert b S) singles)
    have hG : G ⊆ F := by
      intro A hA
      rcases mem_insert.mp hA with rfl | hA
      · exact hsa.1
      · rcases mem_insert.mp hA with rfl | hA
        · exact hsa.2.1
        · exact hSingles hA
    have hcard : G.card ≤ r := by
      have hm : G.card ≤ (singles.card + 1) + 1 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
      rw [hSinglesCard] at hm
      omega
    have hne : G.Nonempty := ⟨_, mem_insert_self _ _⟩
    have hcov : covering G := by
      intro x
      by_cases ha : x = a
      · subst x
        exact ⟨_, mem_insert_self _ _, mem_insert_self _ _⟩
      by_cases hb : x = b
      · subst x
        exact ⟨_, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
      by_cases hx : x ∈ T
      · exact ⟨{x}, mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hx)),
          mem_singleton_self _⟩
      · have hxS : x ∈ S := by simp [hSeq, ha, hb, hx]
        exact ⟨_, mem_insert_self _ _, mem_insert_of_mem hxS⟩
    exact BD.no_small_cover hU hG hcard hne hcov
  exact ⟨T, le_antisymm hUpper hLower, haT, hbT, S, hs, hSeq⟩

private theorem BD.singleton_member {n : ℕ} {F : Family n}
    (hF : BD.Downward F) (hC : covering F) (x : Fin n) : ({x} : Finset (Fin n)) ∈ F := by
  obtain ⟨A, hA, hx⟩ := hC x
  exact hF hA (singleton_subset_iff.mpr hx)

private theorem BD.cover_from_parts {n r : ℕ} {F : Family n}
    (hF : BD.Downward F) (hC : covering F) (hU : unionDeficitAtLeast F r 1)
    {P : Family n} (hP : P ⊆ F) (hPne : P.Nonempty) {T : Finset (Fin n)}
    (hCount : P.card + T.card ≤ r)
    (hall : ∀ x : Fin n, x ∈ T ∨ ∃ A ∈ P, x ∈ A) : False := by
  let G := P ∪ T.image (fun x => ({x} : Finset (Fin n)))
  have hGF : G ⊆ F := by
    intro A hA
    rcases mem_union.mp hA with hP' | hs
    · exact hP hP'
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hs
      exact BD.singleton_member hF hC x
  have hCard : G.card ≤ r :=
    (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans hCount)
  have hGne : G.Nonempty := hPne.mono subset_union_left
  have hFull : covering G := by
    intro x
    rcases hall x with hT | ⟨A, hPA, hx⟩
    · exact ⟨{x}, mem_union_right _ (mem_image_of_mem _ hT), mem_singleton_self _⟩
    · exact ⟨A, mem_union_left _ hPA, hx⟩
  exact BD.no_small_cover hU hGF hCard hGne hFull

-- A singleton from the forced cover has a smaller family of sets through it.
private theorem BD.small_link {n r : ℕ} {F : Family n} {a b x : Fin n}
    {T S : Finset (Fin n)} (hF : BD.Downward F) (hC : covering F)
    (hU : unionDeficitAtLeast F r 1) (hab : a ≠ b)
    (haT : a ∉ T) (hbT : b ∉ T) (hxT : x ∈ T) (hT : T.card + 1 = r)
    (hPair : ({a,b} : Finset (Fin n)) ∈ F) (hLS : insert a S ∈ F) (hRS : insert b S ∈ F)
    (hS : S = univ \ insert a (insert b T)) :
    (BD.withPoint F x).card < 2 ^ (n - (r + 1)) := by
  classical
  have classify (A : Finset (Fin n)) (hAF : A ∈ F) (hx : x ∈ A) :
      A.erase x ⊆ S := by
    intro y hy
    obtain ⟨hyx, hyA⟩ := mem_erase.mp hy
    by_contra hys
    have outside_mem (u : Fin n) (hu : u ∉ S) : u = a ∨ u = b ∨ u ∈ T := by
      simpa only [hS, mem_sdiff, mem_univ, true_and, not_not, mem_insert] using hu
    have hdisj := outside_mem y hys
    have forbidden (z w : Fin n) (hyz : y = z)
        (hIns : insert w S ∈ F) (pair : ∀ u : Fin n, u ∈ S ∨ u = z ∨ u = w ∨ u ∈ T) :
        False := by
      subst y
      let P : Family n := {A, insert w S}
      have hP : P ⊆ F := by
        intro U hU'
        simp only [P, mem_insert, mem_singleton] at hU'
        rcases hU' with rfl | rfl <;> assumption
      have hp : P.card ≤ 2 := by
        exact (card_insert_le _ _).trans (by simp)
      have hCount : P.card + (T.erase x).card ≤ r := by
        rw [card_erase_of_mem hxT]
        have hpos := card_pos.mpr ⟨x, hxT⟩
        omega
      refine BD.cover_from_parts hF hC hU hP ⟨A, mem_insert_self _ _⟩ hCount ?_
      intro u
      rcases pair u with huS | huz | huw | huT
      · exact Or.inr ⟨insert w S, mem_insert_of_mem (mem_singleton_self _), mem_insert_of_mem huS⟩
      · subst u
        exact Or.inr ⟨A, mem_insert_self _ _, hyA⟩
      · subst u
        exact Or.inr ⟨insert w S, mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩
      · by_cases hux : u = x
        · subst u
          exact Or.inr ⟨A, mem_insert_self _ _, hx⟩
        · exact Or.inl (mem_erase.mpr ⟨hux, huT⟩)
    have allPoints (u : Fin n) : u ∈ S ∨ u = a ∨ u = b ∨ u ∈ T := by
      by_cases h : u ∈ S
      · exact Or.inl h
      · exact Or.inr (outside_mem u h)
    rcases hdisj with ha | hb | hyT
    · exact forbidden a b ha hRS allPoints
    · exact forbidden b a hb hLS (fun u => by have h := allPoints u; tauto)
    · let P : Family n := {A, insert a S, insert b S}
      have hP : P ⊆ F := by
        intro U hU'
        simp only [P, mem_insert, mem_singleton] at hU'
        rcases hU' with rfl | rfl | rfl <;> assumption
      have hp : P.card ≤ 3 := by
        calc
          P.card ≤ ({insert a S, insert b S} : Family n).card + 1 := card_insert_le _ _
          _ ≤ 3 := Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1
      let rest := (T.erase x).erase y
      have hyRest : y ∈ T.erase x := mem_erase.mpr ⟨hyx, hyT⟩
      have hpos : 0 < (T.erase x).card := card_pos.mpr ⟨y, hyRest⟩
      have hCount : P.card + rest.card ≤ r := by
        rw [show rest = (T.erase x).erase y from rfl, card_erase_of_mem hyRest, card_erase_of_mem hxT]
        rw [card_erase_of_mem hxT] at hpos
        omega
      refine BD.cover_from_parts hF hC hU hP ⟨A, mem_insert_self _ _⟩ hCount ?_
      intro u
      rcases allPoints u with huS | hua | hub | huT
      · exact Or.inr ⟨insert a S, mem_insert_of_mem (mem_insert_self _ _), mem_insert_of_mem huS⟩
      · subst u
        exact Or.inr ⟨insert a S, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
      · subst u
        exact Or.inr ⟨insert b S,
          mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), mem_insert_self _ _⟩
      · by_cases hux : u = x
        · subst u
          exact Or.inr ⟨A, mem_insert_self _ _, hx⟩
        by_cases huy : u = y
        · subst u
          exact Or.inr ⟨A, mem_insert_self _ _, hyA⟩
        exact Or.inl (mem_erase.mpr ⟨huy, mem_erase.mpr ⟨hux, huT⟩⟩)
  have notWhole : insert x S ∉ F := by
    intro hLarge
    let P : Family n := {insert x S, {a,b}}
    have hP : P ⊆ F := by
      intro A hA
      simp only [P, mem_insert, mem_singleton] at hA
      rcases hA with rfl | rfl <;> assumption
    have hp : P.card ≤ 2 := (card_insert_le _ _).trans (by simp)
    have hCount : P.card + (T.erase x).card ≤ r := by
      rw [card_erase_of_mem hxT]
      have hpos := card_pos.mpr ⟨x, hxT⟩
      omega
    refine BD.cover_from_parts hF hC hU hP ⟨insert x S, mem_insert_self _ _⟩ hCount ?_
    intro u
    by_cases hu : u ∈ S
    · exact Or.inr ⟨insert x S, mem_insert_self _ _, mem_insert_of_mem hu⟩
    have hDist : u = a ∨ u = b ∨ u ∈ T := by
      simpa only [hS, mem_sdiff, mem_univ, true_and, not_not, mem_insert] using hu
    rcases hDist with hua | hub | hT'
    · subst u
      exact Or.inr ⟨{a,b}, mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩
    · subst u
      exact Or.inr ⟨{a,b}, mem_insert_of_mem (mem_singleton_self _),
        mem_insert_of_mem (mem_singleton_self _)⟩
    · by_cases hux : u = x
      · subst u
        exact Or.inr ⟨insert x S, mem_insert_self _ _, mem_insert_self _ _⟩
      · exact Or.inl (mem_erase.mpr ⟨hux, hT'⟩)
  have hSub : BD.withPoint F x ⊆ S.powerset := by
    intro A hA
    obtain ⟨hm, hx⟩ := BD.mem_withPoint.mp hA
    apply mem_powerset.mpr
    simpa [erase_insert hx] using classify (insert x A) hm (mem_insert_self _ _)
  have hNe : BD.withPoint F x ≠ S.powerset := by
    intro he
    have hs : S ∈ BD.withPoint F x := he.symm ▸ mem_powerset.mpr Subset.rfl
    exact notWhole (BD.mem_withPoint.mp hs).1
  have hBound := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSub, hNe⟩)
  have hCard : S.card = n - (r + 1) := by
    rw [hS, card_sdiff, inter_univ, card_univ, Fintype.card_fin,
      card_insert_of_notMem (by simpa [hab] using haT), card_insert_of_notMem hbT]
    congr 1
    omega
  simpa [card_powerset, hCard] using hBound

private theorem BD.remove_and_reduce_arity {n r : ℕ} {F : Family (n + 1)}
    (x : Fin (n + 1)) (hF : BD.Downward F) (hC : covering F)
    (hU : unionDeficitAtLeast F (r + 1) 1) :
    ∃ G : Family n, G.card = (BD.without F x).card ∧ covering G ∧
      unionDeficitAtLeast G r 1 := by
  apply BD.remove_coordinate x (BD.without F x)
  · exact fun A hA => (BD.mem_without.mp hA).2
  · intro y hy
    refine ⟨{y}, BD.mem_without.mpr ⟨BD.singleton_member hF hC y, ?_⟩,
      mem_singleton_self _⟩
    simpa using hy.symm
  · intro f hf
    by_contra! hAll
    let P : Family (n + 1) := insert {x} ((univ : Finset (Fin r)).image f)
    have hPF : P ⊆ F := by
      intro A hA
      rcases mem_insert.mp hA with rfl | hA
      · exact BD.singleton_member hF hC x
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hA
        exact (BD.mem_without.mp (hf i)).1
    have hPC : P.card ≤ r + 1 := by
      apply (card_insert_le _ _).trans
      apply Nat.add_le_add_right
      exact card_image_le.trans_eq (by simp)
    have hCovers : covering P := by
      intro y
      by_cases hy : y = x
      · subst y
        exact ⟨{x}, mem_insert_self _ _, mem_singleton_self _⟩
      · obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp (hAll y hy)
        exact ⟨f i, mem_insert_of_mem (mem_image_of_mem _ hi), hyi⟩
    exact BD.no_small_cover hU hPF hPC ⟨{x}, mem_insert_self _ _⟩ hCovers

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n
  induction n with
  | zero => intro r h; omega
  | succ n ih =>
    intro r hn hr F hC hU
    by_cases hrTwo : r = 2
    · subst r
      exact BD.two_arity hU
    by_cases hnNear : n + 1 ≤ r + 1
    · exact BD.near_full_arity hn hnNear hC hU
    have hdim : 1 ≤ n := by omega
    obtain ⟨H, hFH, hHC, hHU, hHD, hMax⟩ := BD.maximal_family hC hU
    suffices hH : 2 ^ (r + 1) * H.card ≤ (r + 2) * 2 ^ (n + 1) from
      (Nat.mul_le_mul_left _ hFH).trans hH
    by_contra! hBig
    obtain ⟨a, b, hab, hPair⟩ := BD.exists_pair_of_large hHD (by omega) hBig
    by_cases hSmall : (BD.tracesWithEither H a b).card ≤ (BD.tracesMissingBoth H a b).card
    · obtain ⟨A, hCard, ha, hc, hu⟩ := BD.compress_first hHD hHC hHU hab hPair hSmall
      obtain ⟨G, hEq, hgC, hgU⟩ := BD.remove_coordinate a A ha hc hu
      have hIH := ih r hdim hr G hgC hgU
      have hHcount : H.card ≤ 2 * G.card := by simpa only [hEq] using hCard
      apply (not_le_of_gt hBig)
      calc
        2 ^ (r + 1) * H.card ≤ 2 * (2 ^ (r + 1) * G.card) := by
          simpa only [Nat.mul_left_comm] using Nat.mul_le_mul_left (2 ^ (r + 1)) hHcount
        _ ≤ 2 * ((r + 2) * 2 ^ n) := Nat.mul_le_mul_left _ hIH
        _ = _ := by
          rw [pow_succ]
          ring
    · obtain ⟨T, hT, haT, hbT, S, hS, hSeq⟩ :=
        BD.compress_second hHD hHC hHU hMax hab hPair (lt_of_not_ge hSmall)
      have hTN : T.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hTN
      obtain ⟨hLeft, hRight⟩ := mem_inter.mp (mem_sdiff.mp hS).1
      have hLink := BD.small_link hHD hHC hHU hab haT hbT hx hT hPair
        (BD.mem_left.mp hLeft).1 ((BD.mem_right hab).mp hRight).1 hSeq
      subst r
      obtain ⟨G, hEq, hgC, hgU⟩ := BD.remove_and_reduce_arity x hHD hHC hHU
      have hIH := ih T.card hdim (by omega) G hgC hgU
      have hSplit := BD.card_split H x
      have hHcount : H.card ≤ G.card + 2 ^ ((n + 1) - (T.card + 1 + 1)) := by omega
      have hPower : 2 ^ (T.card + 1 + 1) * 2 ^ ((n + 1) - (T.card + 1 + 1)) = 2 ^ (n + 1) := by
        rw [← pow_add]
        congr 1
        omega
      apply (not_le_of_gt hBig)
      calc
        _ ≤ 2 ^ (T.card + 1 + 1) * (G.card + 2 ^ ((n + 1) - (T.card + 1 + 1))) :=
          Nat.mul_le_mul_left _ hHcount
        _ = 2 * (2 ^ (T.card + 1) * G.card) + 2 ^ (n + 1) := by
          rw [Nat.mul_add, hPower, pow_succ (2 : ℕ) (T.card + 1)]
          ring
        _ ≤ 2 * ((T.card + 2) * 2 ^ n) + 2 ^ (n + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hIH) _
        _ = _ := by
          rw [pow_succ]
          ring
