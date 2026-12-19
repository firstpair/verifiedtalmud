import VerifiedTalmud.Catalog
/-! 50b:17–24. Restrict Rabbi Shimon’s contrast to the two stated statuses. The conspiring witnesses follow the ordinary class for the same status. A switch of family alone leaves that class unchanged. For the priest’s daughter take the act specified by the verse and a marital bond as necessary. Widen the scope beyond the younger age and betrothal examples. The next page also considers husbands outside the priesthood. -/
namespace Talmud.TheDaughterAndTheFalseWitnesses
open Catalog

def paragraph17 : List String := ["זוממי", "נשואה", "בת", "כהן", "בכלל", "זוממי", "נשואה", "בת", "ישראל", "וזוממי", "ארוסה", "בת", "כהן", "בכלל", "זוממי", "ארוסה", "בת", "ישראל"]
def paragraph18 : List String := ["ת\"ר", "(ויקרא", "כא,", "ט)", "ובת", "איש", "כהן", "כי", "תחל", "יכול", "אפילו", "חללה", "את", "השבת", "ת\"ל", "(ויקרא", "כא,", "ט)", "לזנות", "בחילולין", "שבזנות", "הכתוב", "מדבר"]
def paragraph19 : List String := ["יכול", "אפילו", "פנויה", "נאמר", "כאן", "אביה", "ונאמר", "להלן", "אביה", "מה", "להלן", "זנות", "עם", "זיקת", "הבעל", "אף", "כאן", "זנות", "עם", "זיקת", "הבעל"]
def paragraph20 : List String := ["או", "אינו", "אומר", "אביה", "אלא", "להוציא", "את", "כל", "האדם", "כשהוא", "אומר", "(ויקרא", "כא,", "ט)", "היא", "מחללת", "הוי", "כל", "אדם", "אמור"]
def paragraph21 : List String := ["הא", "מה", "אני", "מקיים", "אביה", "נאמר", "כאן", "אביה", "ונאמר", "להלן", "אביה", "מה", "להלן", "זנות", "עם", "זיקת", "הבעל", "אף", "כאן", "זנות", "עם", "זיקת", "הבעל"]
def paragraph22 : List String := ["אי", "מה", "להלן", "נערה", "והיא", "ארוסה", "אף", "כאן", "נערה", "והיא", "ארוסה", "נערה", "והיא", "נשואה", "בוגרת", "והיא", "ארוסה", "בוגרת", "והיא", "נשואה", "ואפילו", "הזקינה", "מנין"]
def paragraph23 : List String := ["תלמוד", "לומר", "(ויקרא", "כא,", "ט)", "ובת", "כהן", "מכל", "מקום"]
def paragraph24 : List String := ["בת", "כהן"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
def context50bp13 : List String := ["מאי", "רבי", "שמעון", "דתניא", "רבי", "שמעון", "אומר", "שני", "כללות", "נאמרו", "בבת", "כהן"]
def context50bp16 : List String := ["מה", "כשהוציא", "הכתוב", "נשואה", "מכלל", "נשואה", "להחמיר", "אף", "כשהוציא", "הכתוב", "ארוסה", "מכלל", "ארוסה", "להחמיר"]
def context51ap1 : List String := ["אין", "לי", "אלא", "שניסת", "לכהן", "ניסת", "ללוי", "ולישראל", "לעובד", "כוכבים", "לחלל", "לממזר", "ולנתין", "מניין", "ת\"ל", "(ויקרא", "כא,", "ט)", "ובת", "איש", "כהן", "אע\"פ", "שאינה", "כהנת"]
inductive Bond where
  | none | betrothed | married
  deriving DecidableEq
def witnessClass (_priestly : Bool) (status : Bond) := status
def inScope (bond : Bond) (specifiedAct : Bool) (_young _priestHusband : Bool) :=
  bond != .none && specifiedAct
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context50bp13.drop 4).take 5 = ["רבי", "שמעון", "אומר", "שני", "כללות"]) else
  false

theorem textualCase (a b : Bond) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 9 = ["זוממי", "נשואה", "בת", "כהן", "בכלל", "זוממי", "נשואה", "בת", "ישראל"] ∧
     (words.drop 9).take 9 = ["וזוממי", "ארוסה", "בת", "כהן", "בכלל", "זוממי", "ארוסה", "בת", "ישראל"]) ∧
    (((context50bp16.drop 3).take 4 = ["נשואה", "מכלל", "נשואה", "להחמיר"]) ∧ (witnessClass true a = witnessClass false b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (b : Bond) (act young priest : Bool) :
    ((words.drop 27).take 5 = ["יכול", "אפילו", "חללה", "את", "השבת"] ∧
     (words.drop 37).take 4 = ["בחילולין", "שבזנות", "הכתוב", "מדבר"] ∧
     (words.drop 41).take 3 = ["יכול", "אפילו", "פנויה"] ∧
     (words.drop 76).take 2 = ["היא", "מחללת"] ∧
     (words.drop 101).take 4 = ["זנות", "עם", "זיקת", "הבעל"] ∧
     (words.drop 116).take 3 = ["נערה", "והיא", "נשואה"] ∧
     (words.drop 125).take 3 = ["ואפילו", "הזקינה", "מנין"] ∧
     (words.drop 133).take 4 = ["ובת", "כהן", "מכל", "מקום"] ∧
     (words.drop 137).take 2 = ["בת", "כהן"]) ∧
    (((context51ap1.drop 5).take 3 = ["ניסת", "ללוי", "ולישראל"] ∧ (context51ap1.drop 18).take 6 = ["ובת", "איש", "כהן", "אע\"פ", "שאינה", "כהנת"]) ∧ (inScope b act young priest = true ↔ act = true ∧ (b = .betrothed ∨ b = .married))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases act <;> simp [inScope]

end Talmud.TheDaughterAndTheFalseWitnesses
