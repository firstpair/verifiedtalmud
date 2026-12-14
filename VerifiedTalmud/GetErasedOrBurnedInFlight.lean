import VerifiedTalmud.Catalog
/-! 79a:10–11. The first flag marks a get on its way to come to rest, the second a get that reached the woman’s domain before it was destroyed. Going upward it was never headed to rest, so it does not divorce. Rav Naḥman is cited by abbreviation and not linked. Only when the get preceded the fire; if the fire was there first, the get was from the outset headed to burning. -/
namespace Talmud.GetErasedOrBurnedInFlight
open Catalog

def paragraph10 : List String := ["נמחק:", "א\"ר", "נחמן", "אמר", "רבה", "בר", "אבוה", "לא", "שנו", "אלא", "שנמחק", "דרך", "ירידה", "אבל", "נמחק", "דרך", "עלייה", "לא", "מאי", "טעמא", "מעיקרא", "לא", "למינח", "קאי:"]
def paragraph11 : List String := ["נשרף:", "אמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "לא", "שנו", "אלא", "שקדם", "גט", "לדליקה", "אבל", "קדמה", "דליקה", "לגט", "לא", "מ\"ט", "מעיקרא", "לשריפה", "קאזיל"]

def words : List String := paragraph10 ++ paragraph11
abbrev divorced (headedToRest beforeDestruction : Bool) := headedToRest && beforeDestruction

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 4).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 7).take 6 = ["לא", "שנו", "אלא", "שנמחק", "דרך", "ירידה"]) ∧
    (divorced false r = false ∧ divorced true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 31).take 6 = ["לא", "שנו", "אלא", "שקדם", "גט", "לדליקה"]) ∧
    (divorced h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.GetErasedOrBurnedInFlight
