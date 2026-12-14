import VerifiedTalmud.Catalog
/-! 68b:14–15. Toafot are the ministering angels, re’em the demons. Four hundred parasangs; Ashmedai is not named in these two paragraphs, so only Solomon is linked. -/
namespace Talmud.DemonsAndTheRingOfSolomon
open Catalog

def paragraph14 : List String := ["תרחיה", "גביה", "עד", "דבנייה", "לבית", "המקדש", "יומא", "חד", "הוה", "קאי", "לחודיה", "אמר", "ליה", "כתיב", "(במדבר", "כד,", "ח)", "כתועפות", "ראם", "לו", "ואמרינן", "כתועפות", "אלו", "מלאכי", "השרת", "ראם", "אלו", "השדים", "מאי", "רבותייכו", "מינן"]
def paragraph15 : List String := ["א\"ל", "שקול", "שושילתא", "מינאי", "והב", "לי", "עיזקתך", "ואחוי", "לך", "רבותאי", "שקליה", "לשושילתא", "מיניה", "ויהיב", "ליה", "עיזקתיה", "בלעיה", "אותביה", "לחד", "גפיה", "ברקיעא", "ולחד", "גפיה", "בארעא", "פתקיה", "ארבע", "מאה", "פרסי", "על", "ההיא", "שעתא", "אמר", "שלמה", "(קהלת", "א,", "ג)", "מה", "יתרון", "לאדם", "בכל", "עמלו", "שיעמול", "תחת", "השמש"]

def words : List String := paragraph14 ++ paragraph15
def meaningOf (word : String) : String := if word = "toafot" then "ministering angels" else if word = "reem" then "demons" else ""
abbrev thrownParasangs (gaveRing : Bool) : Nat := if gaveRing then 400 else 0

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 62).take 2 = ["אמר", "שלמה"]) else
  false

theorem textualCase  :
    (inPassage «king-solomon» = true ∧
     (words.drop 21).take 7 = ["כתועפות", "אלו", "מלאכי", "השרת", "ראם", "אלו", "השדים"]) ∧
    (meaningOf "toafot" = "ministering angels" ∧ meaningOf "reem" = "demons") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-solomon» = true ∧
     (words.drop 55).take 4 = ["פתקיה", "ארבע", "מאה", "פרסי"]) ∧
    (thrownParasangs true = 400 ∧ thrownParasangs false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DemonsAndTheRingOfSolomon
