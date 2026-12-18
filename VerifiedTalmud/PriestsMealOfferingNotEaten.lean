import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 74a:13–14. The first flag marks eating; the second marks any other use. The verse joins the prohibition to eating alone. The father of Rabbi Avin has no catalog entry. Clause codes: 1 “shall not be eaten”, 2 “wholly burnt”, 3 both for every meal offering. The first flag selects Abaye, the second an obligatory offering. Rava says a sharp knife is cutting the verse. -/
namespace Talmud.PriestsMealOfferingNotEaten
open Catalog

def paragraph13 : List String := ["תני", "אבוה", "דרבי", "אבין", "(ויקרא", "ו,", "טז)", "כל", "מנחת", "כהן", "כליל", "תהיה", "לא", "תאכל", "לאכילה", "הקשתיה", "ולא", "לדבר", "אחר"]
def paragraph14 : List String := ["מאי", "קא", "אמר", "אמר", "אביי", "הכי", "קא", "אמר", "כל", "מנחת", "כהן", "לא", "תאכל", "חובתו", "כליל", "תהיה", "נדבתו", "א\"ל", "רבא", "סכינא", "חריפא", "מפסקא", "קראי"]

def words : List String := paragraph13 ++ paragraph14
abbrev prohibitionOn (eating otherUse : Bool) : Bool := eating && !otherUse
abbrev clause (abaye obligatory : Bool) : Nat := if abaye then (if obligatory then 1 else 2) else 3

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 23).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 37).take 1 = ["רבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «father-of-rabbi-avin» then decide ((paragraph13.drop 0).take 4 = ["תני", "אבוה", "דרבי", "אבין"]) else
  false

theorem textualCase (e o : Bool) :
    (participant «father-of-rabbi-avin» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 4 = ["לא", "תאכל", "לאכילה", "הקשתיה"]) ∧
    (prohibitionOn e o = true ↔ (e = true ∧ o = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> cases o <;> decide

theorem consequence  :
    (participant «father-of-rabbi-avin» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 6 = ["כל", "מנחת", "כהן", "לא", "תאכל", "חובתו"]) ∧
    (clause true true = 1 ∧ clause true false = 2 ∧ clause false true = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestsMealOfferingNotEaten
