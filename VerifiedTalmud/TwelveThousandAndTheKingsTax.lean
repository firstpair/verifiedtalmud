import VerifiedTalmud.Catalog
/-! 86a:3–5. Twelve thousand men, one month in summer and one in winter. Rav Kahana, who has several bearers, and Rav Ḥama son of the daughter of Ḥasa, who has no catalog entry, are not linked. Two cups, an even number, harmed him; one more made three. -/
namespace Talmud.TwelveThousandAndTheKingsTax
open Catalog

def paragraph3 : List String := ["אמר", "רב", "כהנא", "אישתעי", "לי", "רב", "חמא", "בר", "ברתיה", "דחסא", "רבה", "בר", "נחמני", "אגב", "שמדא", "נח", "נפשיה", "אכלו", "ביה", "קורצא", "בי", "מלכא", "אמרו", "איכא", "חד", "גברא", "ביהודאי", "דקא", "מבטל", "תריסר", "אלפי", "גברי", "מישראל", "ירחא", "בקייטא", "וירחא", "בסתוא", "מכרגא", "דמלכא"]
def paragraph4 : List String := ["שדרו", "פריסתקא", "דמלכא", "בתריה", "ולא", "אשכחיה", "ערק", "ואזל", "מפומבדיתא", "לאקרא", "מאקרא", "לאגמא", "ומאגמא", "לשחין", "ומשחין", "לצריפא", "ומצריפא", "לעינא", "דמים", "ומעינא", "דמים", "לפומבדיתא", "בפומבדיתא", "אשכחיה", "איקלע", "פריסתקא", "דמלכא", "לההוא", "אושפיזא", "דרבה", "קריבו", "תכא", "קמיה", "ואשקוהו", "תרי", "כסי", "ודליוה", "לתכא", "מקמיה", "הדר", "פרצופיה", "לאחוריה"]
def paragraph5 : List String := ["אמרו", "ליה", "מאי", "נעביד", "ליה", "גברא", "דמלכא", "הוא", "אמר", "להו", "קריבו", "תכא", "לקמיה", "ואשקיוהו", "חד", "כסא", "ודליוהו", "לתכא", "מקמיה", "ולתסי", "עבדו", "ליה", "הכי", "ואתסי", "אמר", "מידע", "ידענא", "דגברא", "דקא", "בעינא", "הכא", "הוא", "בחיש", "אבתריה", "ואשכחיה", "אמר", "אזלינא", "מהא", "אי", "מקטל", "קטלו", "לההוא", "גברא", "לא", "מגלינא", "ואי", "נגידי", "מנגדין", "ליה", "מגלינא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 10).take 4 = ["רבה", "בר", "נחמני", "אגב"]) else
  false

theorem textualCase (men summer winter : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 29).take 8 = ["תריסר", "אלפי", "גברי", "מישראל", "ירחא", "בקייטא", "וירחא", "בסתוא"]) ∧
    (men = 12000 → summer = 1 → winter = 1 → men * (summer + winter) = 24000) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2 h3
  subst h1
  subst h2
  subst h3
  decide

theorem consequence (first second : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 72).take 3 = ["ואשקוהו", "תרי", "כסי"] ∧
     (words.drop 94).take 3 = ["ואשקיוהו", "חד", "כסא"]) ∧
    (first = 2 → second = 1 → first + second = 3 ∧ (first + second) % 2 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwelveThousandAndTheKingsTax
