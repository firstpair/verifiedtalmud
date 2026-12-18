import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 75a:12–14. The first flag marks a condition stated before the act, the second a condition about a separate matter. A condition must precede the act, as there. There the condition concerned one matter and the act another; a condition about the very paper of the bill is excluded. -/
namespace Talmud.GadReuvenConditionOrder
open Catalog

def paragraph12 : List String := ["מה", "התם", "תנאי", "קודם", "למעשה", "אף", "כל", "תנאי", "קודם", "למעשה", "לאפוקי", "הכא", "דמעשה", "קודם", "לתנאי"]
def paragraph13 : List String := ["אלא", "אמר", "רבא", "משום", "דמעשה", "קודם", "לתנאי"]
def paragraph14 : List String := ["מתקיף", "לה", "רב", "אדא", "בר", "אהבה", "טעמא", "דמעשה", "קודם", "לתנאי", "הא", "תנאי", "קודם", "למעשה", "לא", "הוי", "גיטא", "מכדי", "כל", "תנאי", "מהיכא", "גמרינן", "להו", "מתנאי", "בני", "גד", "ובני", "ראובן", "מה", "התם", "תנאי", "בדבר", "אחד", "ומעשה", "בדבר", "אחר", "אף", "כל", "לאפוקי", "הכא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev validCondition (conditionFirst separateMatter : Bool) : Bool := conditionFirst && separateMatter

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 16).take 2 = ["אמר", "רבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((paragraph14.drop 2).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «gad» then decide ((paragraph14.drop 24).take 2 = ["בני", "גד"]) else
  if p = «reuben» then decide ((paragraph14.drop 26).take 2 = ["ובני", "ראובן"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «gad» = true ∧
     participant «reuben» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 5).take 5 = ["אף", "כל", "תנאי", "קודם", "למעשה"]) ∧
    (validCondition false s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «gad» = true ∧
     participant «reuben» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 50).take 8 = ["מה", "התם", "תנאי", "בדבר", "אחד", "ומעשה", "בדבר", "אחר"]) ∧
    (validCondition true false = false ∧ validCondition true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GadReuvenConditionOrder
