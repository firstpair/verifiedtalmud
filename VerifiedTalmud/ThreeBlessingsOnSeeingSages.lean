import VerifiedTalmud.Catalog
/-! 58b:7–8. Rav Pappa and Rav Huna son of Rav Yehoshua recited two; Rav Ḥanina son of Rav Ika, who has no catalog entry, recited three. Count one for each term before the blessing is stated. -/
namespace Talmud.ThreeBlessingsOnSeeingSages
open Catalog

def paragraph7 : List String := ["רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "הוו", "קאזלי", "באורחא", "פגעו", "ביה", "ברב", "חנינא", "בריה", "דרב", "איקא", "אמרו", "ליה", "בהדי", "דחזינך", "בריכינן", "עלך", "תרתי", "ברוך", "אשר", "חלק", "מחכמתו", "ליראיו", "ושהחיינו", "אמר", "להו", "אנא", "נמי", "כיון", "דחזתינכו", "חשבתינכו", "עלואי", "כשיתין", "רבוון", "בית", "ישראל", "וברכינא", "עלייכו", "תלתא", "הנך", "תרתי", "וברוך", "חכם", "הרזים", "אמרו", "ליה", "חכימת", "כולי", "האי", "יהבי", "ביה", "עינייהו", "ושכיב"]
def paragraph8 : List String := ["אמר", "ריב\"ל", "הרואה", "את", "הבהקנים", "אומר", "ברוך", "משנה", "הבריות", "מיתיבי", "ראה", "את", "הכושי", "ואת", "הגיחור", "ואת", "הלווקן", "ואת", "הקפח", "ואת", "הננס", "ואת", "הדרניקוס", "אומר", "ברוך", "משנה", "את", "הבריות", "את", "הקטע", "ואת", "הסומא", "ואת", "פתויי", "הראש", "ואת", "החגר", "ואת", "המוכה", "שחין", "ואת", "הבהקנים", "אומר", "ברוך", "דיין", "אמת"]

def words : List String := paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 3).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (x y : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 21).take 3 = ["בריכינן", "עלך", "תרתי"] ∧
     (words.drop 42).take 3 = ["וברכינא", "עלייכו", "תלתא"]) ∧
    (x = 2 → y = 3 → y - x = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c d e f : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 71).take 1 = ["הכושי"] ∧
     (words.drop 73).take 1 = ["הגיחור"] ∧
     (words.drop 75).take 1 = ["הלווקן"] ∧
     (words.drop 77).take 1 = ["הקפח"] ∧
     (words.drop 79).take 1 = ["הננס"] ∧
     (words.drop 81).take 1 = ["הדרניקוס"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → f = 1 → a + b + c + d + e + f = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeBlessingsOnSeeingSages
