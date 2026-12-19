import VerifiedTalmud.Catalog
/-! 8a:16–22. Assign the common feature of the proposed sources, accompanying blood offerings, absence of release from a vow, or absence of a poverty scale. In each case exactly the intended target lacks the feature. Use the peace-offering analogy for the initial duty on kind and owner. Require independent binding force for invalidity. The continuation asks how to extend that force from the fat case to further sins, citing shared excision and common-ground arguments. -/
namespace Talmud.ThreePairwiseObstacles
open Catalog

def paragraph16 : List String := ["מחדא", "לא", "אתיא", "תיתי", "חדא", "מתרתי"]
def paragraph17 : List String := ["בהי", "לא", "לכתוב", "[לא", "לכתוב]", "רחמנא", "בחטאת", "חלב", "ותיתי", "מהנך", "מה", "להנך", "שכן", "יש", "עמהם", "דמים", "אחרים"]
def paragraph18 : List String := ["לא", "לכתוב", "רחמנא", "בחטאת", "נזיר", "ותיתי", "מהנך", "מה", "להנך", "שכן", "אין", "להן", "שאלה"]
def paragraph19 : List String := ["לא", "לכתוב", "רחמנא", "בחטאת", "מצורע", "ותיתי", "מהנך", "מה", "להנך", "שכן", "אין", "באין", "בדלות"]
def paragraph20 : List String := ["אלא", "אמר", "קרא", "(ויקרא", "ז,", "לז)", "זאת", "התורה", "לעולה", "ולמנחה", "וגו'", "הקישו", "הכתוב", "לשלמים", "מה", "שלמים", "בין", "שנוי", "קדש", "בין", "שנוי", "בעלים", "בעינן", "לשמן", "למצוה", "אף", "חטאת", "בין", "שנוי", "קדש", "בין", "שנוי", "בעלים", "בעינן", "לשמן", "למצוה"]
def paragraph21 : List String := ["הילכך", "מצוה", "משלמים", "והנך", "קראי", "לעכב"]
def paragraph22 : List String := ["ואשכחן", "חטאת", "חלב", "דכתיב", "בה", "לחטאת"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
def context8bp1 : List String := ["חטאת", "דעבודת", "כוכבים", "דשמיעת", "הקול", "ובטוי", "שפתים", "וטומאת", "מקדש", "וקדשיו", "דלא", "כתיב", "בהו", "מנלן"]
def context8bp2 : List String := ["חטאת", "דעבודת", "כוכבים", "אתיא", "מחטאת", "חלב", "שכן", "כרת", "כמותה", "והנך", "כולהי", "אתיין", "במה", "הצד:"]
inductive SinCase where
  | fat | nazir | leper
  deriving DecidableEq
inductive Feature where
  | extraBlood | irrevocable | fixedMeans
  deriving DecidableEq
def shared : SinCase → Feature
  | .fat => .extraBlood
  | .nazir => .irrevocable
  | .leper => .fixedMeans
def presentIn (c : SinCase) (f : Feature) := shared c != f
def defective (hasStandard binding changesKind changesOwner : Bool) :=
  hasStandard && binding && (changesKind || changesOwner)

theorem textualCase (sourceCase target : SinCase) :
    ((words.drop 3).take 3 = ["תיתי", "חדא", "מתרתי"] ∧
     (words.drop 12).take 2 = ["בחטאת", "חלב"] ∧
     (words.drop 18).take 5 = ["שכן", "יש", "עמהם", "דמים", "אחרים"] ∧
     (words.drop 26).take 2 = ["בחטאת", "נזיר"] ∧
     (words.drop 32).take 4 = ["שכן", "אין", "להן", "שאלה"] ∧
     (words.drop 39).take 2 = ["בחטאת", "מצורע"] ∧
     (words.drop 45).take 4 = ["שכן", "אין", "באין", "בדלות"]) ∧
    (presentIn sourceCase (shared target) = true ↔ sourceCase ≠ target) := by
  refine ⟨by decide, ?_⟩
  cases sourceCase <;> cases target <;> decide

theorem consequence (k o : Bool) :
    ((words.drop 60).take 3 = ["הקישו", "הכתוב", "לשלמים"] ∧
     (words.drop 65).take 9 = ["בין", "שנוי", "קדש", "בין", "שנוי", "בעלים", "בעינן", "לשמן", "למצוה"] ∧
     (words.drop 86).take 5 = ["מצוה", "משלמים", "והנך", "קראי", "לעכב"] ∧
     (words.drop 91).take 3 = ["ואשכחן", "חטאת", "חלב"]) ∧
    (((context8bp1.drop 0).take 14 = ["חטאת", "דעבודת", "כוכבים", "דשמיעת", "הקול", "ובטוי", "שפתים", "וטומאת", "מקדש", "וקדשיו", "דלא", "כתיב", "בהו", "מנלן"] ∧ (context8bp2.drop 0).take 14 = ["חטאת", "דעבודת", "כוכבים", "אתיא", "מחטאת", "חלב", "שכן", "כרת", "כמותה", "והנך", "כולהי", "אתיין", "במה", "הצד:"]) ∧ (defective true true k o ≠ defective true false k o ↔ k = true ∨ o = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> cases o <;> decide

end Talmud.ThreePairwiseObstacles
