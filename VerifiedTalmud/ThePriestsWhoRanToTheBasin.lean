import VerifiedTalmud.Catalog
/-! 20a:17. The objection assumes returning priests still have their previous sanctification unless dawn cancels it. Treat the washing as required. The reply at 20b:3 invokes Rabbi Elazar son of Rabbi Shimon. Under Rabbi Elazar son of Rabbi Shimon’s view the previous sanctification can continue. The answer in 20b:3 supplies priests new to the shift. -/
namespace Talmud.ThePriestsWhoRanToTheBasin
open Catalog

def words : List String := ["מיתיבי", "ראוהו", "אחיו", "הכהנים", "שירד", "והן", "רצו", "ובאו", "מיהרו", "וקידשו", "ידיהם", "ורגליהם", "מן", "הכיור"]

def context20bp3 : List String := ["לעולם", "כרבי", "אלעזר", "ברבי", "שמעון", "והכא", "במאי", "עסקינן", "בכהני", "חדתי:"]
abbrev wash1768 (servedOvernight dawnInvalidates : Bool) := !servedOvernight || dawnInvalidates
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((context20bp3.drop 1).take 4 = ["כרבי", "אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 1).take 4 = ["ראוהו", "אחיו", "הכהנים", "שירד"] ∧
     (words.drop 8).take 6 = ["מיהרו", "וקידשו", "ידיהם", "ורגליהם", "מן", "הכיור"]) ∧
    (wash1768 s false ≠ wash1768 s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 0).take 1 = ["מיתיבי"] ∧
     (words.drop 5).take 3 = ["והן", "רצו", "ובאו"] ∧
     (words.drop 8).take 4 = ["מיהרו", "וקידשו", "ידיהם", "ורגליהם"]) ∧
    (wash1768 s false = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThePriestsWhoRanToTheBasin
