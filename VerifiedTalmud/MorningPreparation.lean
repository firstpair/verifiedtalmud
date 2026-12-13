import VerifiedTalmud.Catalog
/-! Tamid 28b:5–6. SOURCE: Rabbah's priority rule and the distinction
between heating water and bringing an offering. MODEL: unequal stages on
a natural-number clock. Only two offerings enter the comparison. -/
namespace Talmud.MorningPreparation
open Catalog

def first (p : Person) (daily cakes : Nat) := p = «rabbah-b-nachmani» ∧ daily < cakes
def prep (p : Person) (water cakes : Nat) := p = «rav-yehudah-b-yechezkel» ∧ water < cakes

theorem room (w d : Nat) : ∃ c, first «rabbah-b-nachmani» d c ∧ prep «rav-yehudah-b-yechezkel» w c := by
  exact ⟨w+d+1,⟨rfl,by omega⟩,⟨rfl,by omega⟩⟩

theorem cutoff (w d c : Nat) :
    (first «rabbah-b-nachmani» d c ∧ prep «rav-yehudah-b-yechezkel» w c) ↔ max w d < c := by
  simp [first,prep]
  omega

theorem earlyWater : prep «rav-yehudah-b-yechezkel» 0 2 ∧ first «rabbah-b-nachmani» 1 2 ∧ 0 < (1 : Nat) :=
  ⟨⟨rfl,by decide⟩,⟨rfl,by decide⟩,by decide⟩

theorem conflation (w d : Nat) (h : w < d) : ¬first «rabbah-b-nachmani» d w := by
  intro r
  have a := r.2
  omega

end Talmud.MorningPreparation
