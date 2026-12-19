import VerifiedTalmud.Catalog
/-! 45a:1–2. Do not teach. Absorbed. -/
namespace Talmud.UntilAbsorbedInFlesh
open Catalog

def paragraph1 : List String := ["משום", "דהוה", "נזיר", "וחטאת", "שני", "כתובין", "הבאין", "כאחד", "ואין", "מלמדין"]
def paragraph2 : List String := ["נזיר", "הא", "דאמרן", "חטאת", "מאי", "היא", "דתניא", "(ויקרא", "ו,", "כ)", "כל", "אשר", "יגע", "בבשרה", "יקדש", "וגו'", "יכול", "אפילו", "לא", "בלעה", "ת\"ל", "בבשרה", "(יקדש)", "עד", "שיבלע", "בבשר"]

def words : List String := paragraph1 ++ paragraph2
abbrev absorbed4315 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 8 = ["נזיר", "וחטאת", "שני", "כתובין", "הבאין", "כאחד", "ואין", "מלמדין"]) ∧
    (absorbed4315 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 3 = ["עד", "שיבלע", "בבשר"]) ∧
    (absorbed4315 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilAbsorbedInFlesh
