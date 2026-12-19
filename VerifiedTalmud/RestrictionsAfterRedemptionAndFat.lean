import VerifiedTalmud.Catalog
/-! 15a:15–20. In Rava’s response record prohibition of fat, the extra sanction of excision, and availability of the limiting particle for the parent-offspring case. Prohibition persists in the hypothetical reading. The other two effects depend on the stronger wording. After redemption in the specified blemish case, limit the domain to slaughter for human food, shearing, milking and redemption to feed dogs. The three negative readings leave one of these four. -/
namespace Talmud.RestrictionsAfterRedemptionAndFat
open Catalog

def paragraph15 : List String := ["וליכתוב", "רחמנא", "חלבו", "אי", "כתב", "רחמנא", "חלב", "הוה", "אמינא", "אהני", "היקישא", "ואהני", "קרא"]
def paragraph16 : List String := ["אהני", "היקישא", "למעוטי", "מכרת", "דכי", "כתב", "כרת", "אאוכל", "חלב", "בהמה", "הוא", "דכתיב", "שנא'", "(ויקרא", "ז,", "כה)", "כי", "כל", "אוכל", "חלב", "מן", "הבהמה"]
def paragraph17 : List String := ["ואהני", "קרא", "למיקם", "עליה", "בלאו", "בעלמא", "להכי", "אפקיה", "רחמנא", "בלשון", "דמו", "לומר", "לך", "מה", "דמו", "בכרת", "אף", "חלבו", "בכרת"]
def paragraph18 : List String := ["והא", "תנא", "אך", "ולא", "חלבו", "קאמר"]
def paragraph19 : List String := ["ה\"ק", "אילו", "לא", "נאמר", "דמו", "הייתי", "אומר", "אך", "ולא", "חלבו", "עכשיו", "שנאמר", "דמו", "לאותו", "ואת", "בנו", "הוא", "דאתא:"]
def paragraph20 : List String := ["ואינן", "יוצאין", "לחולין:", "מנא", "הני", "מילי", "דת\"ר", "(דברים", "יב", "טו)", "תזבח", "ולא", "גיזה", "בשר", "ולא", "חלב", "ואכלת", "ולא", "לכלביך", "מכאן", "שאין", "פודין", "את", "הקדשים", "להאכילן", "לכלבים"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
def context15ap13 : List String := ["רבא", "אמר", "אך", "לאותו", "ואת", "בנו", "הוא", "דאתא", "וחלבו", "מדמו", "נפקא", "דכתיב", "(דברים", "טו,", "כג)", "רק", "את", "דמו", "לא", "תאכל"]
def reading (bloodTerm : Bool) := (true, bloodTerm, bloodTerm)
inductive Use where
  | slaughterForFood | shear | milk | feedDogs
  deriving DecidableEq
def permitted (u : Use) := u == .slaughterForFood
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context15ap13.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (term : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["וליכתוב", "רחמנא", "חלבו"] ∧
     (words.drop 13).take 4 = ["אהני", "היקישא", "למעוטי", "מכרת"] ∧
     (words.drop 35).take 6 = ["ואהני", "קרא", "למיקם", "עליה", "בלאו", "בעלמא"] ∧
     (words.drop 48).take 6 = ["מה", "דמו", "בכרת", "אף", "חלבו", "בכרת"] ∧
     (words.drop 54).take 6 = ["והא", "תנא", "אך", "ולא", "חלבו", "קאמר"] ∧
     (words.drop 61).take 9 = ["אילו", "לא", "נאמר", "דמו", "הייתי", "אומר", "אך", "ולא", "חלבו"] ∧
     (words.drop 70).take 8 = ["עכשיו", "שנאמר", "דמו", "לאותו", "ואת", "בנו", "הוא", "דאתא:"]) ∧
    (((context15ap13.drop 8).take 3 = ["וחלבו", "מדמו", "נפקא"]) ∧ ((reading term).1 = (reading (!term)).1 ∧ ((reading term).2 = (true,true) ↔ term = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases term <;> decide

theorem consequence (u : Use) :
    ((words.drop 78).take 3 = ["ואינן", "יוצאין", "לחולין:"] ∧
     (words.drop 88).take 9 = ["תזבח", "ולא", "גיזה", "בשר", "ולא", "חלב", "ואכלת", "ולא", "לכלביך"] ∧
     (words.drop 97).take 7 = ["מכאן", "שאין", "פודין", "את", "הקדשים", "להאכילן", "לכלבים"]) ∧
    (permitted u = true ↔ u ≠ .shear ∧ u ≠ .milk ∧ u ≠ .feedDogs) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.RestrictionsAfterRedemptionAndFat
