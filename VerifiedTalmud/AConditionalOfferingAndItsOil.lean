import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 76b:1–2, 76b:3–4, 76b:5, 76b:6–7, 76b:8. In Rabbi Shimon’s proposed remedy for doubt, require rites appropriate to either possible identity. The shorter eating limit belongs to this special remedy. Under the two hypotheses require a handful for a voluntary offering and seven applications for the purification case. Choosing just one fails in the opposite case. Let capacity denote one log in fixed finite units. If the removed handful fits, adding exactly its amount is necessary and sufficient to refill the measure. Require burning before applications to avoid a diminished remainder. Combine it with the opposite order suggested by the ban raised next. Two strict orders on the same events are inconsistent. In the reply by Rav Yehuda son of Rabbi Shimon ben Pazi citing Rabbi Eliezer, the conditional use as fuel removes the second obstacle in the voluntary branch. A strictly earlier burning can then be scheduled if the later time is positive. -/
namespace Talmud.AConditionalOfferingAndItsOil
open Catalog

def paragraph1 : List String := ["ואם", "לאו", "אשם", "זה", "של", "שלמי", "נדבה", "ואותו", "אשם", "טעון", "שחיטה", "בצפון", "ומתן", "בהונות", "וסמיכה", "ונסכים", "ותנופת", "חזה", "ושוק"]
def paragraph2 : List String := ["ונאכל", "ליום", "ולילה", "תקוני", "גברא", "שאני"]
def paragraph3 : List String := ["התינח", "אשם", "לוג", "מאי", "איכא", "למימר", "דאמר", "לוג", "זה", "יהא", "נדבה", "ודילמא", "לאו", "מצורע", "הוא", "ובעי", "מקמץ", "דמקמיץ"]
def paragraph4 : List String := ["ודילמא", "מצורע", "הוא", "ובעי", "מתן", "שבע", "דיהיב"]
def paragraph5 : List String := ["והא", "חסר", "ליה", "דמייתי", "פורתא", "ומלי", "ליה", "דתנן", "חסר", "הלוג", "עד", "שלא", "יצק", "ימלאנו"]
def paragraph6 : List String := ["והא", "בעי", "הקטרה", "דאקטר", "ליה"]
def paragraph7 : List String := ["אימת", "אי", "בתר", "מתנות", "שבע", "הוו", "להו", "שיריים", "שחסרו", "בין", "קמיצה", "להקטרה", "ואין", "מקטירין", "את", "הקומץ", "עליהן"]
def paragraph8 : List String := ["אי", "קודם", "מתנות", "שבע", "כל", "שממנו", "לאישים", "הרי", "הוא", "בבל", "תקטירו"]
def context76ap11 : List String := ["איתיביה", "רבי", "שמעון", "אומר", "למחרת", "מביא", "אשמו", "ולוגו", "עמו", "ואומר", "אם", "של", "מצורע", "הרי", "זה", "אשמו", "וזה", "לוגו"]
def context76bp9 : List String := ["אמר", "רב", "יהודה", "בריה", "דר\"ש", "בן", "פזי", "דמסיק", "להו", "לשם", "עצים", "דתניא", "רבי", "אליעזר", "אומר", "(ויקרא", "ב,", "יב)", "לריח", "ניחוח", "אי", "אתה", "מעלה", "אבל", "אתה", "מעלה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8

def covers (guilt peace leper : Bool) := if leper then guilt else peace
def possible (burn sprinkle : Nat) (fuel : Bool) := burn < sprinkle ∧ (fuel || sprinkle < burn)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context76ap11.drop 1).take 2 = ["רבי", "שמעון"]) else
  if p = «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» then decide ((context76bp9.drop 1).take 6 = ["רב", "יהודה", "בריה", "דר\"ש", "בן", "פזי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context76bp9.drop 12).take 2 = ["רבי", "אליעזר"]) else
  false

theorem twoSetsOfRites (g p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context76ap11.drop 10).take 8 = ["אם", "של", "מצורע", "הרי", "זה", "אשמו", "וזה", "לוגו"] ∧
     (words.drop 0).take 7 = ["ואם", "לאו", "אשם", "זה", "של", "שלמי", "נדבה"] ∧
     (words.drop 19).take 6 = ["ונאכל", "ליום", "ולילה", "תקוני", "גברא", "שאני"]) ∧
    ((covers g p true = true ∧ covers g p false = true) ↔ g = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases p <;> decide

theorem twoUsesOfOil (s h : Bool) :
    ((words.drop 36).take 6 = ["ודילמא", "לאו", "מצורע", "הוא", "ובעי", "מקמץ"] ∧
     (words.drop 43).take 6 = ["ודילמא", "מצורע", "הוא", "ובעי", "מתן", "שבע"]) ∧
    ((covers s h true ≠ covers s h false) ↔ s ≠ h) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem refilling (capacity taken added : Nat) :
    ((words.drop 53).take 4 = ["דמייתי", "פורתא", "ומלי", "ליה"] ∧
     (words.drop 58).take 6 = ["חסר", "הלוג", "עד", "שלא", "יצק", "ימלאנו"]) ∧
    (taken ≤ capacity → (capacity-taken+added = capacity ↔ added = taken)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem orderingConflict (burn sprinkle : Nat) :
    ((words.drop 64).take 3 = ["והא", "בעי", "הקטרה"] ∧
     (words.drop 70).take 4 = ["אי", "בתר", "מתנות", "שבע"] ∧
     (words.drop 81).take 5 = ["ואין", "מקטירין", "את", "הקומץ", "עליהן"]) ∧
    (¬possible burn sprinkle false) := by
  refine ⟨by decide, ?_⟩
  simp [possible] <;> omega

theorem fuelQualification (s : Nat) :
    (inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context76bp9.drop 7).take 4 = ["דמסיק", "להו", "לשם", "עצים"] ∧
     (words.drop 86).take 11 = ["אי", "קודם", "מתנות", "שבע", "כל", "שממנו", "לאישים", "הרי", "הוא", "בבל", "תקטירו"]) ∧
    ((∃ b, possible b s true) ↔ 0 < s) := by
  refine ⟨by decide, ?_⟩
  simp [possible]
  constructor
  · rintro ⟨b,h⟩
    omega
  · exact fun h => ⟨0,h⟩

end Talmud.AConditionalOfferingAndItsOil
