import VerifiedTalmud.Catalog
/-! 87a:2–4. Three kinds of blood, three of law and three of leprous marks. The place causes: the flags record the chosen place and the court sitting there. -/
namespace Talmud.MattersTooHardForTheJudge
open Catalog

def paragraph2 : List String := ["בין", "דם", "לדם", "בין", "דם", "נדה", "דם", "לידה", "דם", "זיבה", "בין", "דין", "לדין", "בין", "דיני", "נפשות", "דיני", "ממונות", "דיני", "מכות", "בין", "נגע", "לנגע", "בין", "נגעי", "אדם", "נגעי", "בתים", "נגעי", "בגדים"]
def paragraph3 : List String := ["דברי", "אלו", "החרמים", "והערכין", "וההקדשות", "ריבות", "זו", "השקאת", "סוטה", "ועריפת", "עגלה", "וטהרת", "מצורע", "בשעריך", "זו", "לקט", "שכחה", "ופאה"]
def paragraph4 : List String := ["וקמת", "מב\"ד", "ועלית", "מלמד", "שבית", "המקדש", "גבוה", "מא\"י", "וא\"י", "גבוה", "מכל", "הארצות", "אל", "המקום", "מלמד", "שהמקום", "גורם"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev binding (chosenPlace courtSitsThere : Bool) := chosenPlace && courtSitsThere

theorem textualCase (blood law marks : Nat) :
    ((words.drop 3).take 7 = ["בין", "דם", "נדה", "דם", "לידה", "דם", "זיבה"] ∧
     (words.drop 13).take 7 = ["בין", "דיני", "נפשות", "דיני", "ממונות", "דיני", "מכות"] ∧
     (words.drop 23).take 7 = ["בין", "נגעי", "אדם", "נגעי", "בתים", "נגעי", "בגדים"]) ∧
    (blood = 3 → law = 3 → marks = 3 → blood + law + marks = 9) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p c : Bool) :
    ((words.drop 60).take 5 = ["אל", "המקום", "מלמד", "שהמקום", "גורם"]) ∧
    (binding p c = true ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.MattersTooHardForTheJudge
