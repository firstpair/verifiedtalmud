import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 4:2:3. Rav asks for a fully explicit festival gift. Rav Huna gives his son a citron covering either day.
MODEL: Two possible festival dates, each requiring its own applicable clause. Test coverage of the stated contingencies, not every legal means of conveyance.
-/
namespace Talmud.GiftCoverage
open Catalog

def covers (v : Person) (today tomorrow : Prop) (day : Bool) :=
  v = «rav-huna» ∧ if day then today else tomorrow

def explicitGift (v : Person) (applies : Bool → Prop) :=
  v = «rav» ∧ ∀ day, applies day

theorem necessary (a b : Prop) :
    explicitGift «rav» (covers «rav-huna» a b) ↔ a ∧ b := by
  simp [explicitGift,covers,Bool.forall_bool,and_comm]

theorem oneBranch (a b : Prop) :
    (¬ explicitGift «rav» (covers «rav-huna» a b) ∧
      explicitGift «rav» (covers «rav-huna» a True)) ↔ a ∧ ¬ b := by
  rw [necessary,necessary]
  grind

theorem counterexample :
    ∃ a b, covers «rav-huna» a b true ∧ ¬ explicitGift «rav» (covers «rav-huna» a b) := by
  exact ⟨True,False,by simp [covers,explicitGift,Bool.forall_bool]⟩

end Talmud.GiftCoverage
