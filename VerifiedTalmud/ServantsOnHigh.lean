import VerifiedTalmud.Catalog
/-! 43a:17–18. The flag says whether it copies the servants on high. Abaye. -/
namespace Talmud.ServantsOnHigh
open Catalog

def paragraph17 : List String := ["ושמשין", "שאי", "אפשר", "לעשות", "כמותן", "מי", "שרי", "והתניא", "לא", "תעשון", "אתי", "לא", "תעשון", "כדמות", "שמשי", "המשמשים", "לפני", "במרום"]
def paragraph18 : List String := ["אמר", "אביי"]

def words : List String := paragraph17 ++ paragraph18
abbrev forbidden3519 (likeServants : Bool) : Bool := likeServants

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 18).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 7 = ["לא", "תעשון", "כדמות", "שמשי", "המשמשים", "לפני", "במרום"]) ∧
    (forbidden3519 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 18).take 2 = ["אמר", "אביי"]) ∧
    (forbidden3519 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ServantsOnHigh
