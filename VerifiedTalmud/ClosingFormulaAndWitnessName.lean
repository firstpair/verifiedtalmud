import VerifiedTalmud.Catalog
/-! 161a:1–2, 161a:5–6, 161a:7–8, 161a:9. In the qualification of Rabbi Yoḥanan’s rule require both the closing formula’s position and enough room for it. Test only this particular ground of invalidity. Rami bar Ḥama questions Rav Ḥisda about Rav Yirmeya bar Abba’s arrangement. Losing the paired words removes the patronymic form. The residual example name still needs to be checked for a witness designation. For the two shortened forms under discussion compare a bare name with that name followed by the word witness. Read the answer across the page break. A known mismatch independently excludes attribution to the named person even if the surviving words have the right form. -/
namespace Talmud.ClosingFormulaAndWitnessName
open Catalog

def paragraph1 : List String := ["מחק", "פסול", "ואע\"פ", "שמקוים"]
def paragraph2 : List String := ["ולא", "אמרו", "מחק", "פסול", "אלא", "במקום", "שריר", "וקיים", "וכשיעור", "שריר", "וקיים"]
def paragraph5 : List String := ["וליחוש", "דלמא", "מתרמיא", "ריעותיה", "בשיטה", "אחרונה", "וגייז", "ליה", "לשיטה", "אחרונה", "וגייז", "ליה", "לראובן", "בהדיה", "ומתכשר", "בבן", "יעקב", "עד", "דתנן", "בן", "איש", "פלוני", "עד", "כשר"]
def paragraph6 : List String := ["דכתיב", "ראובן", "בן", "בחד", "דרא", "ויעקב", "עד", "עלוויה"]
def paragraph7 : List String := ["וליחוש", "דלמא", "גייז", "ליה", "לראובן", "בן", "ומתכשר", "ביעקב", "עד", "דתנן", "איש", "פלוני", "עד", "כשר"]
def paragraph8 : List String := ["דלא", "כתיב", "עד"]
def paragraph9 : List String := ["ואיבעית", "אימא", "לעולם", "דכתב", "עד", "דידעינן", "בה", "דהא", "חתימות", "ידא"]
def context160bp18 : List String := ["וליחוש", "דלמא", "מחיק", "ליה", "לשריר", "וקיים", "וכתב", "מאי", "דבעי", "והדר", "כתב", "שריר", "וקיים", "הא", "אמר", "ר'", "יוחנן", "תלויה", "מקויימת", "כשרה"]
def context160bp13 : List String := ["אמר", "ליה", "רמי", "בר", "חמא", "לרב", "חסדא", "לרב", "הונא", "דאמר", "בין", "קשר", "לקשר", "קא", "סלקא", "דעתין", "בין", "קשר", "לקשר", "מגואי", "והא", "ההוא", "מקושר", "דקאתא", "לקמיה", "דרבי", "ואמר", "רבי", "אין", "זמן", "בזה", "אמר", "ליה", "רבי", "שמעון", "ברבי", "לרבי", "שמא", "בין", "קשריו", "מובלע", "פלייה", "וחזייה", "ואם", "איתא", "אין", "זמן", "בזה", "ואין", "עדים", "בזה", "מיבעי", "ליה"]
def context161ap3 : List String := ["ולר'", "ירמיה", "בר", "אבא", "דאמר", "אחורי", "הכתב", "וכנגד", "הכתב", "מבחוץ", "ליחוש", "דלמא", "כתיב", "מגואי", "מאי", "דבעי", "ומחתים", "סהדי", "יתירי", "מאבראי", "ואמר", "אנא", "לרבות", "בעדים", "הוא", "דעבדי"]
def context161bp1 : List String := ["לאו", "דיעקב", "הוא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9

def suspect (atClose fits : Bool) := atClose && fits
def recognizable (patronymic witnessWord : Bool) := patronymic || witnessWord
def attributable (form verifiedHand : Bool) := form && verifiedHand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context160bp18.drop 16).take 4 = ["יוחנן", "תלויה", "מקויימת", "כשרה"]) else
  if p = «rami-b-hama» then decide ((context160bp13.drop 2).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-chisda» then decide ((context160bp13.drop 5).take 2 = ["לרב", "חסדא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((context161ap3.drop 1).take 3 = ["ירמיה", "בר", "אבא"]) else
  false

theorem erasure (place room : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["מחק", "פסול", "ואע\"פ", "שמקוים"] ∧
     (words.drop 9).take 6 = ["במקום", "שריר", "וקיים", "וכשיעור", "שריר", "וקיים"]) ∧
    ((suspect place room = true ↔ place = true ∧ room = true)) := by
  refine ⟨by decide, ?_⟩
  cases place <;> cases room <;> decide

theorem pairedWords (designation : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 29).take 4 = ["ומתכשר", "בבן", "יעקב", "עד"] ∧
     (words.drop 40).take 7 = ["ראובן", "בן", "בחד", "דרא", "ויעקב", "עד", "עלוויה"]) ∧
    (recognizable false designation = designation ∧ recognizable true designation = true) := by
  refine ⟨by decide, ?_⟩
  cases designation <;> decide

theorem withoutTitle :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 53).take 3 = ["ומתכשר", "ביעקב", "עד"] ∧
     (words.drop 61).take 3 = ["דלא", "כתיב", "עד"]) ∧
    (recognizable false false = false ∧ recognizable false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem handwriting (form : Bool) :
    (inPassage «rav-chisda» = true ∧
     (context161bp1.drop 0).take 3 = ["לאו", "דיעקב", "הוא"] ∧
     (words.drop 66).take 8 = ["לעולם", "דכתב", "עד", "דידעינן", "בה", "דהא", "חתימות", "ידא"]) ∧
    (attributable form false = false ∧ attributable form true = form) := by
  refine ⟨by decide, ?_⟩
  cases form <;> decide

end Talmud.ClosingFormulaAndWitnessName
