import VerifiedTalmud.Catalog
/-! 36b:2–3. The first flag marks a priest who served drunk with wine, the second one who served with overgrown hair. Either one is listed among those liable to death at the hand of Heaven. Ravina here is taken as ravina-(i), the Amora who usually objects in this style; this identification is assumed. The first flag says the matter is monetary, the second that it is ritual. After the reversal, Rabbi Meir rejects the inference in monetary matters and accepts it in ritual ones; the sota is a ritual matter that involves money, so it is treated as monetary. -/
namespace Talmud.RavinaOnDrunkAndUnkemptPriests
open Catalog

def paragraph2 : List String := ["מתקיף", "ליה", "רבינא", "ובאיסורא", "לית", "ליה", "אלא", "מעתה", "שתויי", "יין.", "ופרועי", "ראש", "דבמיתה", "הכי", "נמי", "דלית", "ליה", "לר\"מ", "והתנן", "אלו", "שבמיתה", "שתויי", "יין", "ופרועי", "ראש"]
def paragraph3 : List String := ["אלא", "לעולם", "תיפוך", "כי", "לית", "ליה", "בממונא", "באיסורא", "אית", "ליה", "ושאני", "סוטה", "דאיסורא", "דאית", "ביה", "ממונא", "הוא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev deathPenalty (drunk unkempt : Bool) : Bool := drunk || unkempt
abbrev infersPositive (monetary ritual : Bool) : Bool := ritual && !monetary

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  false

theorem textualCase (d u : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 19).take 6 = ["אלו", "שבמיתה", "שתויי", "יין", "ופרועי", "ראש"]) ∧
    (deathPenalty d u = false ↔ d = false ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases u <;> decide

theorem consequence (r : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 28).take 7 = ["כי", "לית", "ליה", "בממונא", "באיסורא", "אית", "ליה"]) ∧
    (infersPositive false r = r ∧ infersPositive true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RavinaOnDrunkAndUnkemptPriests
