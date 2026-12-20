import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 60b:7, 60b:10, 60b:11. Rava treats an off-season change of purpose as displacing the Paschal designation. For Rav Adda bar Ahava’s objection test an initial explicit designation against a possibly uncertain default under the same override. Allow a change of the entire party exactly if departure and replacement are both possible. This tests the example against Rava’s distinction between the designated purpose and the current diners. Contrast Rav Pappa’s proposed transfer with Rava’s objection about scope across the four rites. Require agreement of scope as an additional premise to that transfer, without assuming every proposed distinction ultimately stands. -/
namespace Talmud.DisplacingADefaultAndChangingOwners
open Catalog

def paragraph7 : List String := ["אלמא", "אתי", "שלא", "לשמו", "ומפיק", "ליה", "מידי", "לשמו", "כי", "שחיט", "נמי", "לשמו", "ושלא", "לשמו", "אתי", "שלא", "לשמו", "ומפיק", "ליה", "מידי", "לשמו"]
def paragraph10 : List String := ["דילמא", "מימשכי", "הני", "ואתי", "אחריני", "ומימני", "עלויה", "(אחריני)", "דתנן", "נמנין", "ומושכין", "את", "ידיהם", "ממנו", "עד", "שישחט"]
def paragraph11 : List String := ["איבעיא", "להו", "פסח", "ששחטו", "בשאר", "ימות", "השנה", "בשינוי", "בעלים", "מהו", "שינוי", "בעלים", "כשינוי", "קודש", "דמי", "ומכשיר", "ליה", "או", "לא"]
def context60bp6 : List String := ["מאי", "הוי", "עלה", "אמר", "רבא", "פסח", "ששחטו", "בשאר", "ימות", "השנה", "לשמו", "ושלא", "לשמו", "כשר", "דהא", "סתמו", "לשמו", "קאי", "ואפילו", "הכי", "כי", "שחיט", "ליה", "שלא", "לשמו", "כשר"]
def context60bp8 : List String := ["א\"ל", "רב", "אדא", "בר", "אהבה", "לרבא", "דילמא", "שאני", "היכא", "דאמר", "מהיכא", "דלא", "אמר", "דהא", "לאוכליו", "ושלא", "לאוכליו", "כשר", "וכל", "היכא", "דשחיט", "ליה", "שלא", "לאוכליו", "לחודיה", "פסול", "ואמאי", "הא", "סתמא", "לאוכליו", "קאי", "אלא", "שאני", "היכא", "דאמר", "מהיכא", "דלא", "אמר", "הכי", "נמי", "שאני", "היכא", "דאמר", "מהיכא", "דלא", "אמר"]
def context60bp9 : List String := ["א\"ל", "מידי", "איריא", "בשלמא", "התם", "כמה", "דלא", "עקר", "ליה", "בשחיטה", "סתמיה", "ודאי", "לשמו", "קאי", "אלא", "הכא", "סתמיה", "לאוכליו", "קאי"]
def context60bp12 : List String := ["אמר", "רב", "פפא", "אמריתא", "לשמעתא", "קמיה", "דרבא", "הואיל", "ושינוי", "קודש", "פוסלו", "בזמנו", "ושינוי", "בעלים", "פוסלו", "בזמנו", "מה", "שינוי", "קודש", "שפוסלו", "בזמנו", "מכשירו", "לאחר", "זמנו", "אף", "שינוי", "בעלים", "שפוסלו", "בזמנו", "מכשירו", "לאחר", "זמנו"]
def context60bp13 : List String := ["ואמר", "לי", "לא", "אם", "אמרת", "בשינוי", "קודש", "שכן", "פסולו", "בגופו", "וישנו", "בארבע", "עבודות"]
def context61ap1 : List String := ["וישנו", "לאחר", "מיתה", "וישנו", "בצבור", "כביחיד", "תאמר", "בשינוי", "בעלים", "דאין", "פסולו", "בגופו", "ואינו", "בארבע", "עבודות", "ואינו", "לאחר", "מיתה", "ואינו", "בצבור", "כביחיד"]
def context61ap2 : List String := ["ואף", "על", "גב", "דתרתי", "לאו", "דוקא", "תרתי", "מיהא", "דוקא", "דמאי", "שנא", "שינוי", "בעלים", "דלא", "הוי", "פסולו", "בגופו", "דפסולו", "מחשבה", "בעלמא", "היא", "שינוי", "קודש", "נמי", "פסולו", "מחשבה", "בעלמא", "היא"]
def words : List String := paragraph7 ++ paragraph10 ++ paragraph11

def remains (spoken certain overrides : Bool) := (spoken || certain) && !overrides
def defaultFixed (withdraw replaceGroup : Bool) := !(withdraw && replaceGroup)
def byAnalogy (timely sameScope : Bool) := timely && sameScope

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context60bp6.drop 3).take 2 = ["אמר", "רבא"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((context60bp8.drop 1).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «rav-pappa» then decide ((context60bp12.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem spokenOrSilent (c o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     (context60bp9.drop 10).take 4 = ["סתמיה", "ודאי", "לשמו", "קאי"] ∧
     (words.drop 1).take 7 = ["אתי", "שלא", "לשמו", "ומפיק", "ליה", "מידי", "לשמו"]) ∧
    (remains true c o ≠ remains false c o ↔ c = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases o <;> decide

theorem replacingDiners (d r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 4 = ["ואתי", "אחריני", "ומימני", "עלויה"] ∧
     (words.drop 35).take 2 = ["עד", "שישחט"]) ∧
    (remains true (defaultFixed d r) false ≠ remains false (defaultFixed d r) false ↔ d = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem blockedAnalogy (t s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (context60bp13.drop 10).take 3 = ["וישנו", "בארבע", "עבודות"] ∧
     (context61ap1.drop 12).take 3 = ["ואינו", "בארבע", "עבודות"] ∧
     (context61ap2.drop 6).take 3 = ["תרתי", "מיהא", "דוקא"] ∧
     (words.drop 47).take 9 = ["שינוי", "בעלים", "כשינוי", "קודש", "דמי", "ומכשיר", "ליה", "או", "לא"]) ∧
    (byAnalogy t s ≠ t ↔ t = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.DisplacingADefaultAndChangingOwners
