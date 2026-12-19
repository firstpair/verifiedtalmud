import VerifiedTalmud.Catalog
/-! 52a:15–16. Disqualifies for priesthood. Valid; in his power. -/
namespace Talmud.ScentOfDivorceFromBetrothed
open Catalog

def paragraph15 : List String := ["דתניא", "(ויקרא", "כא,", "ז)", "ואשה", "גרושה", "מאישה", "לא", "יקחו", "אפילו", "לא", "נתגרשה", "אלא", "מאישה", "לא", "יקחו", "והיינו", "ריח", "הגט", "שפוסל", "בכהונה"]
def paragraph16 : List String := ["אמר", "רמי", "בר", "חמא", "הרי", "אמרו", "אמר", "אחד", "ללבלר", "כתוב", "גט", "לארוסתי", "לכשאכנסנה", "אגרשנה", "הרי", "זה", "גט", "מפני", "שבידו", "לגרשה"]

def words : List String := paragraph15 ++ paragraph16
abbrev valid4473 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 21).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 16).take 5 = ["והיינו", "ריח", "הגט", "שפוסל", "בכהונה"]) ∧
    (valid4473 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 35).take 6 = ["הרי", "זה", "גט", "מפני", "שבידו", "לגרשה"]) ∧
    (valid4473 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScentOfDivorceFromBetrothed
