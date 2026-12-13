import VerifiedTalmud.Catalog

/-!
SOURCE: Tamid 33a:2. Anonymous report of about one kav. Compare Yoma
43b:11 and 44b:11–14, which cites this passage explicitly.
MODEL: full transfer up to capacity, measuring both pans in Jerusalem
kav. Exact amounts idealize the approximate report in Tamid.
-/
namespace Talmud.PanOverflow
open Catalog

def lost (load capacity : Nat) := load - capacity

def reading (speaker : Person) (load capacity : Nat) :=
  (speaker = «rav-chisda» ∧ load=4 ∧ capacity=2) ∨
  (speaker = «rav-ashi» ∧ load=5 ∧ capacity=3)

theorem inferLoad (load : Nat) :
    lost load 3 = 1 ↔ load = 4 := by
  unfold lost
  omega

theorem differentReport (v : Person) (n c : Nat) (r : reading v n c) :
    (v = «rav-chisda» ∨ v = «rav-ashi») ∧ lost n c = 2 ∧ lost n c ≠ 1 := by
  unfold reading at r
  unfold lost
  grind

theorem noIdentification :
    ¬∃ f : Nat → Nat, ∀ v n c, reading v n c →
      (v = «rav-chisda» ∨ v = «rav-ashi») → f (lost n c) = c := by
  rintro ⟨f,h⟩
  have a := h «rav-chisda» 4 2 (Or.inl ⟨rfl,rfl,rfl⟩) (Or.inl rfl)
  have b := h «rav-ashi» 5 3 (Or.inr ⟨rfl,rfl,rfl⟩) (Or.inr rfl)
  simp [lost] at a b
  omega

theorem tolerance (v : Person) (n c error : Nat) (r : reading v n c) :
    (v = «rav-chisda» ∨ v = «rav-ashi») ∧ (lost n c ≤ 1+error ↔ 1 ≤ error) := by
  have a := differentReport _ _ _ r
  exact ⟨a.1, by omega⟩

end Talmud.PanOverflow
