import VerifiedTalmud.Catalog
/-! 79b:3–5. The first flag marks nested courtyards rather than baskets, the second that the bill reached the airspace of the outer walls. Abaye says she is divorced once it reaches that airspace, since the outer walls guard the inner courtyard. The flags are as before. With baskets she is not divorced even when it reaches the inner basket’s airspace, as it has not yet come to rest. -/
namespace Talmud.BillOfDivorceInNestedCourtyards
open Catalog

def paragraph3 : List String := ["אמר", "אביי", "שתי", "חצרות", "זו", "לפנים", "מזו", "פנימית", "שלה", "וחיצונה", "שלו", "ומחיצות", "החיצונות", "עודפות", "על", "הפנימיות", "וזרקו", "לה", "כיון", "שהגיע", "לאויר", "מחיצות", "החיצונה", "הרי", "זו", "מגורשת"]
def paragraph4 : List String := ["מאי", "טעמא", "פנימית", "גופה", "במחיצות", "החיצונה", "קא", "מינטרה"]
def paragraph5 : List String := ["מה", "שאין", "כן", "בקופות", "שתי", "קופות", "זו", "בתוך", "זו", "פנימית", "שלה", "וחיצונה", "שלו", "וזרקו", "לה", "אפילו", "הגיע", "לאויר", "פנימית", "אינה", "מגורשת"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev divorced (courtyards reachedOuterAir : Bool) : Bool := courtyards && reachedOuterAir

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "שתי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 18).take 8 = ["כיון", "שהגיע", "לאויר", "מחיצות", "החיצונה", "הרי", "זו", "מגורשת"]) ∧
    (divorced true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 49).take 6 = ["אפילו", "הגיע", "לאויר", "פנימית", "אינה", "מגורשת"]) ∧
    (divorced false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BillOfDivorceInNestedCourtyards
