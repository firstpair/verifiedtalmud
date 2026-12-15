import VerifiedTalmud.Catalog
/-! 127a:5–7. Assume one basket per trip with two jars in one account and three in the other. Compare equal quantities of jars fitting exactly into baskets of three. -/
namespace Talmud.CountingJarsRatherThanTrips
open Catalog

def paragraph5 : List String := ["איבעיא", "להו", "הני", "ארבע", "וחמש", "קופות", "דקאמר", "בארבע", "וחמש", "קופות", "אין", "טפי", "לא", "אלמא", "למעוטי", "בהילוכא", "עדיף", "או", "דילמא", "למעוטי", "משוי", "עדיף"]
def paragraph6 : List String := ["ת\"ש", "דתני", "חדא", "מפנין", "אפילו", "ארבע", "וחמש", "קופות", "של", "כדי", "שמן", "ושל", "כדי", "יין", "ותניא", "אידך", "בעשר", "ובחמש", "עשרה", "מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "מעוטי", "בהילוכא", "עדיף", "ומר", "סבר", "מעוטי", "במשוי", "עדיף"]
def paragraph7 : List String := ["לא", "דכ\"ע", "מעוטי", "בהילוכא", "עדיף", "ומי", "סברת", "בעשר", "ובחמש", "עשרה", "אקופות", "קאי", "אכדין", "קאי", "ולא", "קשיא", "הא", "דמשתקלי", "חד", "חד", "בקופה", "והא", "דמישתקלי", "תרי", "תרי", "והא", "דמשתקלי", "תלתא", "תלתא", "ובדקורי", "דהרפניא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev jars (trips load : Nat) := trips * load

theorem textualCase (n : Nat) :
    ((words.drop 38).take 3 = ["בעשר", "ובחמש", "עשרה"] ∧
     (words.drop 65).take 4 = ["אקופות", "קאי", "אכדין", "קאי"]) ∧
    (jars n 2 = 10 ∧ jars n 3 = 15 ↔ n = 5) := by
  refine ⟨by decide, ?_⟩
  unfold jars
  omega

theorem consequence (singles triples : Nat) :
    ((words.drop 73).take 3 = ["חד", "חד", "בקופה"] ∧
     (words.drop 78).take 2 = ["תרי", "תרי"] ∧
     (words.drop 82).take 2 = ["תלתא", "תלתא"]) ∧
    (jars singles 1 = jars triples 3 → singles = triples + 2 * triples) := by
  refine ⟨by decide, ?_⟩
  unfold jars
  omega

end Talmud.CountingJarsRatherThanTrips
