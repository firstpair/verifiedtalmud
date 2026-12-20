import VerifiedTalmud.Catalog
/-! 17a:11, 17a:15. Rabbi Yoḥanan reports Rabbi Shimon ben Yoḥai. In this version Joseph stands for victory and Issachar for discernment. Check that exchanging the tribal label changes the assigned image. In the new mishna fix a positive even loss. Compare normal walking with its tied cord and unusual hopping cases, using the full and half schedules introduced just above. -/
namespace Talmud.TwoTribalAnalogiesAndTwoChickenCases
open Catalog

def paragraph11 : List String := ["אית", "דאמרי", "אויביו", "נופלין", "לפניו", "כיוסף", "דכתיב", "(דברים", "לג,", "יז)", "בהם", "עמים", "ינגח", "יחדו", "אפסי", "ארץ", "וזוכה", "לבינה", "כיששכר", "דכתיב", "(דברי", "הימים", "א", "יב,", "לג)", "ומבני", "יששכר", "יודעי", "בינה", "לעתים", "לדעת", "מה", "יעשה", "ישראל"]
def paragraph15 : List String := ["התרנגולין", "מועדין", "להלך", "כדרכן", "ולשבר", "היה", "דליל", "קשור", "ברגליו", "או", "שהיה", "מהדס", "ומשבר", "את", "הכלים", "משלם", "חצי", "נזק"]
def context17ap8 : List String := ["א\"ר", "יוחנן", "משום", "ר\"ש", "בן", "יוחאי", "מאי", "דכתיב", "(ישעיהו", "לב,", "כ)", "אשריכם", "זורעי", "על", "כל", "מים", "משלחי", "רגל", "השור", "והחמור", "כל", "העוסק", "בתורה", "ובגמילות", "חסדים", "זוכה", "לנחלת", "שני", "שבטים"]
def context17ap10 : List String := ["וזוכה", "לנחלת", "שני", "שבטים", "זוכה", "לכילה", "כיוסף", "דכתיב", "(בראשית", "מט,", "כב)", "בן", "פורת", "יוסף", "בנות", "צעדה", "עלי", "שור", "וזוכה", "לנחלת", "יששכר", "דכתיב", "(בראשית", "מט,", "יד)", "יששכר", "חמור", "גרם"]
def context17ap14 : List String := ["היתה", "מבעטת", "או", "שהיו", "צרורות", "מנתזין", "מתחת", "רגליה", "ושברה", "את", "הכלים", "משלם", "חצי", "נזק", "דרסה", "על", "הכלי", "ושברתו", "ונפל", "על", "כלי", "ושברו", "על", "הראשון", "משלם", "נזק", "שלם", "ועל", "האחרון", "משלם", "חצי", "נזק"]
def words : List String := paragraph11 ++ paragraph15

inductive Reward where
  | victory | insight
  deriving DecidableEq
def secondReading (joseph : Bool) : Reward := if joseph then .victory else .insight
def chicken (cord hopping : Bool) (half : Nat) := if cord || hopping then half else 2*half

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context17ap8.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((context17ap8.drop 2).take 4 = ["משום", "ר\"ש", "בן", "יוחאי"]) else
  if p = «joseph» then decide ((words.drop 5).take 1 = ["כיוסף"]) else
  if p = «issachar» then decide ((words.drop 18).take 1 = ["כיששכר"]) else
  false

theorem allocations (tribe : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «joseph» = true ∧
     inPassage «issachar» = true ∧
     (context17ap10.drop 4).take 3 = ["זוכה", "לכילה", "כיוסף"] ∧
     (words.drop 2).take 4 = ["אויביו", "נופלין", "לפניו", "כיוסף"] ∧
     (words.drop 16).take 3 = ["וזוכה", "לבינה", "כיששכר"]) ∧
    (secondReading tribe ≠ secondReading (!tribe) ∧ (secondReading tribe = .victory ↔ tribe = true)) := by
  refine ⟨by decide, ?_⟩
  cases tribe <;> decide

theorem walking (n : Nat) (cord hop : Bool) :
    ((context17ap14.drop 22).take 10 = ["על", "הראשון", "משלם", "נזק", "שלם", "ועל", "האחרון", "משלם", "חצי", "נזק"] ∧
     (words.drop 34).take 5 = ["התרנגולין", "מועדין", "להלך", "כדרכן", "ולשבר"] ∧
     (words.drop 39).take 13 = ["היה", "דליל", "קשור", "ברגליו", "או", "שהיה", "מהדס", "ומשבר", "את", "הכלים", "משלם", "חצי", "נזק"]) ∧
    (0 < n → (chicken cord hop n < chicken false false n ↔ cord = true ∨ hop = true)) := by
  refine ⟨by decide, ?_⟩
  cases cord <;> cases hop <;> simp [chicken] <;> omega

end Talmud.TwoTribalAnalogiesAndTwoChickenCases
