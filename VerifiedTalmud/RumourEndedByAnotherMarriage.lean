import VerifiedTalmud.Catalog
/-! 24b:12–13. The flags mark witnesses to the adultery, children from her first husband, and Rav’s view. On Rav’s view only witnesses decide. Without witnesses she leaves only if she has no children from her first husband; with witnesses she leaves even with several children. -/
namespace Talmud.RumourEndedByAnotherMarriage
open Catalog

def paragraph12 : List String := ["אמר", "לך", "רב", "הוא", "הדין", "דאע\"ג", "דלא", "אתא", "אחר", "ואפסקיה", "לקלא", "אי", "איכא", "עדים", "מפקינן", "אי", "ליכא", "עדים", "לא", "מפקינן", "והכי", "קאמר", "דאע\"ג", "דאתא", "אחר", "ואפסקיה", "לקלא", "לכתחלה", "לא", "יכנוס"]
def paragraph13 : List String := ["מיתיבי", "בד\"א", "כשאין", "לה", "בנים", "אבל", "יש", "לה", "בנים", "לא", "תצא", "ואם", "באו", "עדי", "טומאה", "אפילו", "יש", "לה", "כמה", "בנים", "תצא"]

def words : List String := paragraph12 ++ paragraph13
abbrev removed (witnesses hasChildren ravView : Bool) : Bool := witnesses || (!ravView && !hasChildren)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "לך", "רב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 11).take 9 = ["אי", "איכא", "עדים", "מפקינן", "אי", "ליכא", "עדים", "לא", "מפקינן"]) ∧
    (removed false c true = false ∧ removed true c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 35).take 6 = ["אבל", "יש", "לה", "בנים", "לא", "תצא"]) ∧
    (removed false false false = true ∧ removed false true false = false ∧ removed true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RumourEndedByAnotherMarriage
