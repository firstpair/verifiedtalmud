import VerifiedTalmud.Catalog
/-! 29a:8–10. The flags mark that the blower is himself obligated, that he blows for one of his own kind, and that his status is in doubt. Whoever is not obligated cannot discharge others. He discharges his own kind but not another kind; the tumtum and the half-slave discharge no one, because their own obligation or status is uncertain in another way. -/
namespace Talmud.WhoCanBlowForOthers
open Catalog

def paragraph8 : List String := ["חרש", "שוטה", "וקטן", "אין", "מוציאין", "את", "הרבים", "ידי", "חובתן", "זה", "הכלל", "כל", "שאינו", "מחוייב", "בדבר", "אינו", "מוציא", "את", "הרבים", "ידי", "חובתן:"]
def paragraph9 : List String := ["גמ׳", "ת\"ר", "הכל", "חייבין", "בתקיעת", "שופר", "כהנים", "ולוים", "וישראלים", "גרים", "ועבדים", "משוחררים", "וטומטום", "ואנדרוגינוס", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין"]
def paragraph10 : List String := ["טומטום", "אינו", "מוציא", "לא", "את", "מינו", "ולא", "את", "שאינו", "מינו", "אנדרוגינוס", "מוציא", "את", "מינו", "אבל", "לא", "את", "שאינו", "מינו", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "אינו", "מוציא", "לא", "את", "מינו", "ולא", "את", "שאינו", "מינו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev mayDischarge (blowerObligated sameKind ambiguous : Bool) : Bool := blowerObligated && (!ambiguous || sameKind)

theorem textualCase (s a : Bool) :
    ((words.drop 11).take 8 = ["כל", "שאינו", "מחוייב", "בדבר", "אינו", "מוציא", "את", "הרבים"]) ∧
    (mayDischarge false s a = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence  :
    ((words.drop 51).take 9 = ["אנדרוגינוס", "מוציא", "את", "מינו", "אבל", "לא", "את", "שאינו", "מינו"]) ∧
    (mayDischarge true true true = true ∧ mayDischarge true false true = false ∧ mayDischarge true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoCanBlowForOthers
