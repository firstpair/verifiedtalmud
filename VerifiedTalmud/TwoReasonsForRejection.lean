import VerifiedTalmud.Catalog
/-! 47a:14–15. Rabbi Yoḥanan’s ruling at 47a:12 could be restricted to self-caused rejection. The model gives each isolated teaching only its own case. Conversely, one could limit 47a:13 to inability to recover at will. Taking both teachings removes either restriction. -/
namespace Talmud.TwoReasonsForRejection
open Catalog

def paragraph14 : List String := ["וצריכא", "דאי", "אשמעינן", "קמייתא", "משום", "דאיהו", "דחה", "נפשיה", "בידים", "אבל", "האי", "דממילא", "קא", "דחי", "אימא", "כישן", "דמי"]
def paragraph15 : List String := ["ואי", "אשמעינן", "הכא", "משום", "דאין", "בידו", "לחזור", "אבל", "התם", "דבידו", "לחזור", "אימא", "לא", "צריכא"]

def words : List String := paragraph14 ++ paragraph15
def context47ap12 : List String := ["אמר", "עולא", "א\"ר", "יוחנן", "אכל", "חלב", "והפריש", "קרבן", "והמיר", "דתו", "וחזר", "בו", "הואיל", "ונדחה", "ידחה"]
def wouldInferRejection (taughtVoluntary voluntaryCase : Bool) :=
  taughtVoluntary == voluntaryCase
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context47ap12.drop 2).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (voluntary : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 4 = ["דאיהו", "דחה", "נפשיה", "בידים"] ∧
     (words.drop 14).take 3 = ["אימא", "כישן", "דמי"]) ∧
    (wouldInferRejection true voluntary = voluntary) := by
  refine ⟨by decide, ?_⟩
  cases voluntary <;> decide

theorem consequence (voluntary : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 4 = ["משום", "דאין", "בידו", "לחזור"] ∧
     (words.drop 24).take 7 = ["אבל", "התם", "דבידו", "לחזור", "אימא", "לא", "צריכא"]) ∧
    ((wouldInferRejection true voluntary || wouldInferRejection false voluntary) = true) := by
  refine ⟨by decide, ?_⟩
  cases voluntary <;> decide

end Talmud.TwoReasonsForRejection
