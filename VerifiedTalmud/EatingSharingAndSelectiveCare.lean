import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 99a:3–4, 99a:5–6, 99a:17–18, 99a:19–20. Allow eating to minors, and extend the service-based share to blemished priests. Separate the two predicates by characterizing the case where only eating is allowed. Exclude current service and minority. In that restricted comparison the allocation extension tracks present eating, and allowing any future fitness could enlarge the class. The report by Yustai son of Rabbi Matun in Rabbi Yoḥanan’s name motivates the distinction. Both proposed major exposures still affect ordinary purity. Model the objection without equating their purification times. Model Rabbi Yirmeya’s distinction between guarding against impurity and guarding against disqualification. The basket and shovel supply the example of divided attention. -/
namespace Talmud.EatingSharingAndSelectiveCare
open Catalog

def paragraph3 : List String := ["הרי", "קטן", "דאינו", "ראוי", "לחיטוי", "ואוכל", "אלא", "מאי", "יאכלנה", "יחלקנה", "ראוי", "לחיטוי", "חולק", "שאינו", "ראוי", "לחיטוי", "אינו", "חולק"]
def paragraph4 : List String := ["הרי", "בעל", "מום", "דאינו", "ראוי", "לחיטוי", "וחולק", "בעל", "מום", "רחמנא", "רבייה", "(ויקרא", "ו,", "כב)", "כל", "זכר", "בכהנים", "לרבות", "בעל", "מום"]
def paragraph5 : List String := ["ואימא", "כל", "זכר", "לרבות", "טבול", "יום", "מסתברא", "בעל", "מום", "ה\"ל", "לרבויי", "שכן", "אוכל"]
def paragraph6 : List String := ["אדרבה", "טבול", "יום", "הוה", "ליה", "לרבויי", "דלאורתא", "מיחזא", "חזי", "השתא", "מיהא", "הא", "לא", "חזי"]
def paragraph17 : List String := ["לא", "קשיא", "הא", "דאסח", "דעתיה", "מטמא", "מת", "הא", "דאסח", "דעתיה", "מטמא", "שרץ"]
def paragraph18 : List String := ["טמא", "שרץ", "טמא", "מעלייא", "הוא", "הערב", "שמש", "בעי", "ועוד", "אפילו", "תרומה", "נמי"]
def paragraph19 : List String := ["א\"ר", "ירמיה", "באומר", "נשמרתי", "מדבר", "המטמאני", "ולא", "נשמרתי", "מדבר", "הפוסלני"]
def paragraph20 : List String := ["ומי", "איכא", "נטירותא", "לפלגא", "אין", "והתניא", "עודהו", "הסל", "על", "ראשו"]
def context99ap1 : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "ר\"ל", "דאמר", "קרא", "(ויקרא", "ו,", "יט)", "הכהן", "המחטא", "אותה", "יאכלנה", "כהן", "המחטא", "יאכל", "שאינו", "מחטא", "אינו", "אוכל"]
def context99ap16 : List String := ["היסח", "הדעת", "שלישי", "ושביעי", "בעי", "דא\"ר", "יוסטאי", "ברבי", "מתון", "א\"ר", "יוחנן", "היסח", "הדעת", "צריך", "הזאה", "שלישי", "ושביעי"]
def context99bp1 : List String := ["ומגריפה", "בתוכו", "ואמר", "לבי", "על", "הסל", "ואין", "לבי", "על", "המגריפה", "הסל", "טהור", "והמגריפה", "טמאה"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20

def eats (ready blemish child : Bool) := ready || blemish || child
def assigned (ready blemish : Bool) := ready || blemish
def exposure (guardsMajor guardsMinor : Bool) := (!guardsMajor, !guardsMajor || !guardsMinor)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context99ap1.drop 4).take 2 = ["אמר", "ר\"ל"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 89).take 2 = ["א\"ר", "ירמיה"]) else
  if p = «yustai-ben-matun» then decide ((context99ap16.drop 6).take 1 = ["יוסטאי"]) else
  if p = «rebbi-mattun» then decide ((context99ap16.drop 7).take 2 = ["ברבי", "מתון"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context99ap16.drop 9).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem twoVerbs (r b c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 6 = ["הרי", "קטן", "דאינו", "ראוי", "לחיטוי", "ואוכל"] ∧
     (words.drop 32).take 6 = ["כל", "זכר", "בכהנים", "לרבות", "בעל", "מום"]) ∧
    (eats r b c ≠ assigned r b ↔ r = false ∧ b = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> cases c <;> decide

theorem presentFitness (b later : Bool) :
    ((words.drop 44).take 7 = ["מסתברא", "בעל", "מום", "ה\"ל", "לרבויי", "שכן", "אוכל"] ∧
     (words.drop 60).take 5 = ["השתא", "מיהא", "הא", "לא", "חזי"]) ∧
    (assigned false b ≠ (eats false b false || later) ↔ b = false ∧ later = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases later <;> decide

theorem majorRisk (g : Bool) :
    (inPassage «yustai-ben-matun» = true ∧
     inPassage «rebbi-mattun» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 67).take 10 = ["הא", "דאסח", "דעתיה", "מטמא", "מת", "הא", "דאסח", "דעתיה", "מטמא", "שרץ"] ∧
     (words.drop 82).take 7 = ["הערב", "שמש", "בעי", "ועוד", "אפילו", "תרומה", "נמי"]) ∧
    (exposure false g = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem dividedCare (m d : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (context99bp1.drop 10).take 4 = ["הסל", "טהור", "והמגריפה", "טמאה"] ∧
     (words.drop 92).take 7 = ["נשמרתי", "מדבר", "המטמאני", "ולא", "נשמרתי", "מדבר", "הפוסלני"] ∧
     (words.drop 99).take 4 = ["ומי", "איכא", "נטירותא", "לפלגא"]) ∧
    (exposure m d = (false,true) ↔ m = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

end Talmud.EatingSharingAndSelectiveCare
