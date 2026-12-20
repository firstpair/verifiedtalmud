import VerifiedTalmud.Catalog
/-! 2b:1, 2b:5–6, 2b:7–8, 2b:12–13. In Hillel’s explanation test a presumption that otherwise applies. The current adverse observation adds one reason, leaving a separate prior contrary status for the next comparison. Separate the prior impurity of the person who immersed from the bath’s present deficiency. The two disputes share a present finding. Count reasons only, leaving their legal effect separate. Take a nonnegative loss measured in units. A progressive loss and one concentrated at the end can have the same total, while differing earlier. This motivates the separate answer counting adverse factors. Use the barrel version of the same objection. The second factor is the prior untithed status of the produce. Treat Rabbi Ḥanina of Sura’s attribution to Rabbi Shimon separately from the count, which alone does not establish certainty. -/
namespace Talmud.CompetingPresumptionsAndTwoDefects
open Catalog

def paragraph1 : List String := ["כיון", "דמגופה", "קחזיא", "לא", "אמרינן", "אוקמה", "אחזקתה"]
def paragraph5 : List String := ["התם", "משום", "דאיכא", "למימר", "העמד", "טמא", "על", "חזקתו", "ואימא", "לא", "טבל", "אדרבה", "העמד", "מקוה", "על", "חזקתו", "ואימא", "לא", "חסר", "הרי", "חסר", "לפניך"]
def paragraph6 : List String := ["הכא", "נמי", "הרי", "דם", "לפניך", "השתא", "הוא", "דחזאי", "הכא", "נמי", "השתא", "הוא", "דחסר"]
def paragraph7 : List String := ["הכי", "השתא", "התם", "איכא", "למימר", "חסר", "ואתא", "חסר", "ואתא", "הכא", "מי", "איכא", "למימר", "חזאי", "ואתא", "חזאי", "ואתא", "ומאי", "קושיא", "דלמא", "הגס", "הגס", "חזיתיה"]
def paragraph8 : List String := ["התם", "איכא", "תרתי", "לריעותא", "הכא", "איכא", "חדא", "לריעותא"]
def paragraph12 : List String := ["הרי", "החמיץ", "לפניך", "הכא", "נמי", "הרי", "דם", "לפניך", "השתא", "הוא", "דחזאי", "התם", "נמי", "השתא", "הוא", "דהחמיץ"]
def paragraph13 : List String := ["הכי", "השתא", "התם", "איכא", "למימר", "החמיץ", "ואתא", "החמיץ", "ואתא", "הכא", "מי", "איכא", "למימר", "חזאי", "ואתא", "חזאי", "ואתא", "ומאי", "קושיא", "דלמא", "הגס", "הגס", "חזיתיה"]
def context2ap6 : List String := ["גמ׳", "מאי", "טעמיה", "דשמאי", "קסבר", "העמד", "אשה", "על", "חזקתה", "ואשה", "בחזקת", "טהורה", "עומדת", "והלל", "כי", "אמר", "העמד", "דבר", "על", "חזקתו", "היכא", "דלית", "ליה", "ריעותא", "מגופיה", "אבל", "איתתא"]
def context2bp3 : List String := ["לשמאי", "קשיא", "למפרע"]
def context2bp2 : List String := ["ומאי", "שנא", "ממקוה", "דתנן", "מקוה", "שנמדד", "ונמצא", "חסר", "כל", "טהרות", "שנעשו", "על", "גביו", "למפרע", "בין", "בר\"ה", "בין", "ברה\"י", "טמאות"]
def context2bp16 : List String := ["א\"ר", "חנינא", "מסורא", "מאן", "תנא", "חבית", "ר\"ש", "היא", "דלגבי", "מקוה", "נמי", "ספקא", "משוי", "ליה"]
def context2bp14 : List String := ["התם", "איכא", "תרתי", "לריעותא", "הכא", "איכא", "חדא", "לריעותא"]
def words : List String := paragraph1 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph12 ++ paragraph13

def defects (opposing present : Bool) : Nat :=
  (if opposing then 1 else 0) + (if present then 1 else 0)
def gradual (finished : Nat) (stage : Nat) := min finished stage

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((context2ap6.drop 13).take 1 = ["והלל"]) else
  if p = «shammai» then decide ((context2bp3.drop 0).take 1 = ["לשמאי"]) else
  if p = «rav-hanina-from-sura» then decide ((context2bp16.drop 1).take 2 = ["חנינא", "מסורא"]) else
  if p = «shimon-bar-yochai» then decide ((context2bp16.drop 6).take 2 = ["ר\"ש", "היא"]) else
  false

theorem internal (i : Bool) :
    (inPassage «hillel» = true ∧
     (context2ap6.drop 20).take 5 = ["היכא", "דלית", "ליה", "ריעותא", "מגופיה"] ∧
     (words.drop 0).take 7 = ["כיון", "דמגופה", "קחזיא", "לא", "אמרינן", "אוקמה", "אחזקתה"]) ∧
    (defects false i = 0 ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem bath (p : Bool) :
    (inPassage «shammai» = true ∧
     (context2bp2.drop 4).take 4 = ["מקוה", "שנמדד", "ונמצא", "חסר"] ∧
     (words.drop 11).take 4 = ["העמד", "טמא", "על", "חזקתו"] ∧
     (words.drop 29).take 5 = ["הכא", "נמי", "הרי", "דם", "לפניך"]) ∧
    (defects p true > defects false true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem gradualLoss (k n : Nat) :
    ((context2bp2.drop 4).take 4 = ["מקוה", "שנמדד", "ונמצא", "חסר"] ∧
     (words.drop 47).take 4 = ["חסר", "ואתא", "חסר", "ואתא"] ∧
     (words.drop 65).take 8 = ["התם", "איכא", "תרתי", "לריעותא", "הכא", "איכא", "חדא", "לריעותא"]) ∧
    (0 < k → k < n → gradual n k > 0 ∧ gradual n k < n ∧ gradual n k + (n-k) = n) := by
  refine ⟨by decide, ?_⟩
  unfold gradual
  omega

theorem wine (p q : Bool) :
    (inPassage «rav-hanina-from-sura» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context2bp14.drop 0).take 4 = ["התם", "איכא", "תרתי", "לריעותא"] ∧
     (words.drop 73).take 3 = ["הרי", "החמיץ", "לפניך"] ∧
     (words.drop 94).take 4 = ["החמיץ", "ואתא", "החמיץ", "ואתא"]) ∧
    (defects p q = 2 ↔ p = true ∧ q = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

end Talmud.CompetingPresumptionsAndTwoDefects
