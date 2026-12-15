import VerifiedTalmud.Catalog
/-! 102a:6. Fix the late guarantee in the cited opinion. Coordinates measure eligible assets before any cap for the debt. Measure unsold and sold assets separately under the rule cited by Rava. -/
namespace Talmud.GuaranteeFollowingTheSignatures
open Catalog

def words : List String := ["אמר", "רבא", "כתנאי", "ערב", "היוצא", "אחר", "חיתום", "שטרות", "גובה", "מנכסים", "בני", "חורין"]

abbrev recover (free sold : Nat) := (free, 0 * sold)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (f s n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 5 = ["ערב", "היוצא", "אחר", "חיתום", "שטרות"]) ∧
    (recover f (s + n) = recover f s) := by
  refine ⟨by decide, ?_⟩
  simp [recover]

theorem consequence (f s : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 4 = ["גובה", "מנכסים", "בני", "חורין"]) ∧
    ((recover f s).1 + (recover f s).2 = 0 ↔ f = 0) := by
  refine ⟨by decide, ?_⟩
  simp

end Talmud.GuaranteeFollowingTheSignatures
