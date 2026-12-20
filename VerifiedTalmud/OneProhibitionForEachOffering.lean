import VerifiedTalmud.Catalog
/-! 17b:1, 17b:12. In Rabbi Shimon’s sequence test eating the burnt offering by a priest inside the courtyard after sprinkling. For this eater only an early time or a location beyond the courtyard could trigger the displayed comparisons, holding the city boundary fixed. Rava’s five prohibitions in Rabbi Shimon’s account raise a distinction between norms and punishments. Use the verse’s repeated specifications as independent warnings for the listed norms, with the remaining legal conditions assumed. -/
namespace Talmud.OneProhibitionForEachOffering
open Catalog

def paragraph1 : List String := ["אלא", "לאוכל", "מן", "העולה", "לאחר", "זריקה", "אפילו", "בפנים", "שהוא", "לוקה"]
def paragraph12 : List String := ["והא", "אנן", "תנן", "אלו", "הן", "הלוקין"]
def context17bp11 : List String := ["והאמר", "רבא", "זר", "שאכל", "מן", "העולה", "לפני", "זריקה", "חוץ", "לחומה", "לרבי", "שמעון", "לוקה", "חמש", "חמשה", "איסורין", "הוו"]
def context17ap18 : List String := ["אם", "לאוכלן", "חוץ", "לחומה", "ק\"ו", "ממעשר", "אם", "לפני", "זריקה", "קל", "וחומר", "מתודה", "ושלמים", "אם", "לאחר", "זריקה", "ק\"ו", "מבכור", "אם", "חוץ", "לקלעים", "קל", "וחומר", "מחטאת", "ואשם", "הא", "לא", "בא", "הכתוב"]
def context17bp10 : List String := ["וכי", "מזהירין", "מן", "הדין", "הא", "אפילו", "למאן", "דאמר", "עונשין", "מן", "הדין", "אין", "מזהירין", "מן", "הדין", "איסורא", "בעלמא"]
def context18ap1 : List String := ["אלא", "קרא", "יתירא", "הוא", "מכדי", "כתיב", "(דברים", "יב,", "ו)", "והבאת", "שם", "ואכלת", "לפני", "ה'", "אלהיך", "במקום", "וגו", "לכתוב", "רחמנא", "לא", "תוכל", "לאוכלם", "מיהדר", "מפרש", "בהו", "רחמנא", "למה", "לי"]
def context18ap2 : List String := ["אלא", "ליחודי", "להו", "לאוי", "לכל", "חד", "וחד"]
def words : List String := paragraph1 ++ paragraph12

def coveredByPrior (outsideWall early ordinaryOutsider outsideCourt : Bool) :=
  outsideWall || early || ordinaryOutsider || outsideCourt
def counts (independent : Bool) (n : Nat) := if independent then n else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context17bp11.drop 0).take 2 = ["והאמר", "רבא"]) else
  if p = «shimon-bar-yochai» then decide ((context17bp11.drop 10).take 4 = ["לרבי", "שמעון", "לוקה", "חמש"]) else
  false

theorem residualCase (e o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context17ap18.drop 18).take 11 = ["אם", "חוץ", "לקלעים", "קל", "וחומר", "מחטאת", "ואשם", "הא", "לא", "בא", "הכתוב"] ∧
     (words.drop 1).take 9 = ["לאוכל", "מן", "העולה", "לאחר", "זריקה", "אפילו", "בפנים", "שהוא", "לוקה"]) ∧
    (coveredByPrior false e false o = false ↔ e = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases o <;> decide

theorem enumeration (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context17bp10.drop 11).take 4 = ["אין", "מזהירין", "מן", "הדין"] ∧
     (context18ap1.drop 22).take 6 = ["מיהדר", "מפרש", "בהו", "רחמנא", "למה", "לי"] ∧
     (context18ap2.drop 1).take 6 = ["ליחודי", "להו", "לאוי", "לכל", "חד", "וחד"] ∧
     (words.drop 10).take 6 = ["והא", "אנן", "תנן", "אלו", "הן", "הלוקין"]) ∧
    (counts true n ≠ counts false n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [counts] <;> omega

end Talmud.OneProhibitionForEachOffering
