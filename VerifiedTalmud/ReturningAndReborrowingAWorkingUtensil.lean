import VerifiedTalmud.Catalog
/-! 103a:5. Follow Rav Nahman’s wording as explained in the aligned edition. Compare an indefinite grant with an exhausted finite grant while the utensil remains serviceable. Construct a possible count beyond any proposed cap. This does not claim that a physical object lasts forever. -/
namespace Talmud.ReturningAndReborrowingAWorkingUtensil
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "שואל", "אדם", "בטובו", "לעולם"]

abbrev available (limit : Option Nat) (returns : Nat) := match limit with | none => true | some n => decide (returns < n)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 7 = ["אמר", "רב", "נחמן", "שואל", "אדם", "בטובו", "לעולם"]) ∧
    (available none (n + 1) = available none n ∧ available (some (n + 1)) (n + 1) = false) := by
  refine ⟨by decide, ?_⟩
  simp [available]

theorem consequence (cap : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 2 = ["בטובו", "לעולם"]) ∧
    (∃ n > cap, available none n = true) := by
  refine ⟨by decide, ?_⟩
  exact ⟨cap + 1, by omega, by simp [available]⟩

end Talmud.ReturningAndReborrowingAWorkingUtensil
