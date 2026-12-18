import VerifiedTalmud.Catalog
/-! 41a:15–16. The angel addresses Ketina at 41a:12. Test the personal obligation proposal with separate conditions for actual wear and garment eligibility. Let a denote deliberate selection to avoid the duty. Restrict the criticism to wearing a deliberately selected exempt garment. -/
namespace Talmud.ChoosingAnExemptCloak
open Catalog

def paragraph15 : List String := ["אלא", "מאי", "חובת", "גברא", "הוא", "נהי", "דחייביה", "רחמנא", "כי", "מיכסי", "טלית", "דבת", "חיובא", "כי", "מיכסי", "טלית", "דלאו", "בת", "חיובא", "היא", "מי", "חייביה", "רחמנא"]
def paragraph16 : List String := ["אלא", "הכי", "קאמר", "ליה", "טצדקי", "למיפטר", "נפשך", "מציצית"]

def words : List String := paragraph15 ++ paragraph16
def context41ap12 : List String := ["ופליגא", "דמלאכא", "דמלאכא", "אשכחי'", "לרב", "קטינא", "דמיכסי", "סדינא", "אמר", "ליה", "קטינא", "קטינא", "סדינא", "בקייטא", "וסרבלא", "בסיתוא", "ציצית", "של", "תכלת", "מה", "תהא", "עליה"]
abbrev due1965 (worn subject : Bool) := worn && subject
def inPassage (p : Person) : Bool :=
  if p = «rav-ketina» then decide ((context41ap12.drop 4).take 2 = ["לרב", "קטינא"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rav-ketina» = true ∧
     (words.drop 8).take 5 = ["כי", "מיכסי", "טלית", "דבת", "חיובא"] ∧
     (words.drop 13).take 7 = ["כי", "מיכסי", "טלית", "דלאו", "בת", "חיובא", "היא"]) ∧
    (w ≠ due1965 w s ↔ w = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (a w s : Bool) :
    (inPassage «rav-ketina» = true ∧
     (words.drop 27).take 4 = ["טצדקי", "למיפטר", "נפשך", "מציצית"]) ∧
    ((a && w && !s) = true ↔ a = true ∧ w = true ∧ due1965 w s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> cases s <;> decide

end Talmud.ChoosingAnExemptCloak
