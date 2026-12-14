import VerifiedTalmud.Catalog
/-! 65a:7–9. A sela a month is twelve a year against ten. Twelve maneh is twelve hundred dinars against a thousand. The first flag records that the money is already due. Rent falls due only at the end, so the lower price is a discount; a sale price is due at once. -/
namespace Talmud.RentMayRiseSaleMayNot
open Catalog

def paragraph7 : List String := ["מתני׳", "מרבין", "על", "השכר", "ואין", "מרבין", "על", "המכר", "כיצד", "השכיר", "לו", "את", "חצרו", "ואמר", "לו", "אם", "מעכשיו", "אתה", "נותן", "לי", "הרי", "הוא", "לך", "בעשר", "סלעים", "לשנה", "ואם", "של", "חודש", "בחודש", "סלע", "לחודש", "מותר", "מכר", "לו", "את", "שדהו", "ואמר", "לו", "אם", "מעכשיו", "אתה", "נותן", "לי", "הרי", "היא", "שלך", "באלף", "זוז", "אם", "לגורן", "בשנים", "עשר", "מנה", "אסור:"]
def paragraph8 : List String := ["גמ׳", "מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא", "רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "שכירות", "אינה", "משתלמת", "אלא", "בסוף", "והאי", "כיון", "דלא", "מטא", "זמניה", "למיגבא", "לאו", "אגר", "נטר", "ליה", "משווא", "הוא", "דהכי", "שויא", "והאי", "דקאמר", "ליה", "אם", "מעכשיו", "אתה", "נותן", "לי", "הרי", "הוא", "לך", "בעשר", "סלעים", "לשנה", "אוזולי", "הוא", "דקא", "מוזיל", "גביה"]
def paragraph9 : List String := ["סיפא", "כיון", "דזביני", "נינהו", "ובעי", "למישקל", "דמי", "מעכשיו", "הלכך", "אגר", "נטר", "ליה", "הוא", "ואסור", "אמר", "רבא", "דקו", "בה", "רבנן", "בהא", "מילתא", "ואוקמוה", "אקרא", "(ויקרא", "כה,", "נג)", "כשכיר", "שנה", "בשנה", "שכירות", "של", "שנה", "זו", "אינה", "משתלמת", "אלא", "בשנה", "אחרת:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev waitingFee (dueNow paidLater : Bool) := dueNow && paidLater

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 62).take 3 = ["רבה", "ורב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 63).take 2 = ["ורב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 119).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (r y p c : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 10 = ["בעשר", "סלעים", "לשנה", "ואם", "של", "חודש", "בחודש", "סלע", "לחודש", "מותר"] ∧
     (words.drop 47).take 8 = ["באלף", "זוז", "אם", "לגורן", "בשנים", "עשר", "מנה", "אסור:"]) ∧
    (r = 12 → y = 10 → p = 12 * 100 → c = 1000 → r - y = 2 ∧ p - c = 200) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d l : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 67).take 5 = ["שכירות", "אינה", "משתלמת", "אלא", "בסוף"] ∧
     (words.drop 105).take 8 = ["סיפא", "כיון", "דזביני", "נינהו", "ובעי", "למישקל", "דמי", "מעכשיו"]) ∧
    (waitingFee d l = true ↔ d = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

end Talmud.RentMayRiseSaleMayNot
