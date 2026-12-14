import VerifiedTalmud.Catalog
/-! 74a:2. In the rebuke to Rabbah bar bar Ḥana, compare the two verb forms. The first counting verb takes threads and the second coils. Neither school’s numerical standard is supplied in this paragraph. -/
namespace Talmud.BarHanaTwoCounts
open Catalog

def words : List String := ["כי", "אתאי", "לקמיה", "דרבנן", "אמרו", "לי", "כל", "אבא", "חמרא", "וכל", "בר", "בר", "חנה", "סיכסא", "למאי", "הלכתא", "עבדת", "הכי", "למידע", "אי", "כבית", "שמאי", "אי", "כבית", "הלל", "איבעי", "לך", "למימני", "חוטין", "ולמימני", "חוליות"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def strand := letters (words.getD 27 "")
def coil := letters (words.getD 29 "")

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 12).take 1 = ["חנה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 25).take 6 = ["איבעי", "לך", "למימני", "חוטין", "ולמימני", "חוליות"]) ∧
    (coil = letters "ו" ++ strand) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 19).take 6 = ["אי", "כבית", "שמאי", "אי", "כבית", "הלל"] ∧
     (words.drop 27).take 4 = ["למימני", "חוטין", "ולמימני", "חוליות"]) ∧
    (letters (words.getD 28 "") = letters "חוטין" ∧ letters (words.getD 30 "") = letters "חוליות") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarHanaTwoCounts
