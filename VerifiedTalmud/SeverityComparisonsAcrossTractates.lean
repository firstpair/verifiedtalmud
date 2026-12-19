import VerifiedTalmud.Catalog
import VerifiedTalmud.BurningVersusStoningSeverity
/-! 50a:1, 50a:2–4, 50a:5–7, 50a:8–10, 50a:11–13, 50a:14–16, 50a:20–22, 50a:23–25. Reuse the ordinal scale of the Jerusalem discussion. The Rabbis distinguish betrothal from marriage for the priest’s daughter. Larger values indicate greater severity. The answer compares the instigators with the town’s inhabitants despite the further loss of the latter’s property. Against the objection from striking a parent, compare the penalties of a betrothed and married Israelite woman in this case. Test the comparison with the sword for both sanctions in the verbal analogy. The rank model checks the stated ordering. Within the married cases the Rabbis place burning above strangulation. The answer gives the offense against the foundation of belief precedence over the appeal to the honor of parents. This completes the six pairwise comparisons. Although the rankings differ, both give the same strict comparison in the married cases. The instigator comparison is followed across the page by a second route through strangulation. Chain those two strict inequalities. -/
namespace Talmud.SeverityComparisonsAcrossTractates
open Catalog

def paragraph1 : List String := ["קסברי", "רבנן", "נשואה", "יוצאה", "לשריפה", "ולא", "ארוסה", "ומדאפקה", "רחמנא", "לארוסה", "בסקילה", "ש\"מ", "סקילה", "חמורה"]
def paragraph2 : List String := ["סקילה", "חמורה", "מסייף", "שכן", "ניתנה", "למגדף", "ולעובד", "עבודת", "כוכבים", "ומאי", "חומרא", "כדאמרן"]
def paragraph3 : List String := ["אדרבה", "סייף", "חמור", "שכן", "ניתן", "לאנשי", "עיר", "הנדחת", "ומאי", "חומרא", "שכן", "ממונן", "אבד"]
def paragraph4 : List String := ["אמרת", "איזה", "כח", "מרובה", "כח", "המדיח", "או", "כח", "הנידח", "הוי", "אומר", "כח", "המדיח", "ותניא", "מדיחי", "עיר", "הנדחת", "בסקילה"]
def paragraph5 : List String := ["סקילה", "חמורה", "מחנק", "שכן", "ניתן", "למגדף", "ולעובד", "עבודת", "כוכבים", "ומאי", "חומרא", "כדאמרן"]
def paragraph6 : List String := ["אדרבה", "חנק", "חמור", "שכן", "ניתן", "למכה", "אביו", "ואמו", "ומאי", "חומרא", "שכן", "הוקש", "כבודן", "לכבוד", "המקום"]
def paragraph7 : List String := ["מדאפקיה", "רחמנא", "לארוסה", "בת", "ישראל", "מכלל", "נשואה", "בת", "ישראל", "מחנק", "לסקילה", "ש\"מ", "סקילה", "חמורה"]
def paragraph8 : List String := ["שריפה", "חמורה", "מסייף", "שכן", "ניתנה", "לבת", "כהן", "שזינתה", "ומאי", "חומרא", "שכן", "מחללת", "את", "אביה"]
def paragraph9 : List String := ["אדרבה", "סייף", "חמור", "שכן", "ניתן", "לאנשי", "עיר", "הנדחת", "ומאי", "חומרא", "שכן", "ממונן", "אבד"]
def paragraph10 : List String := ["נאמר", "אביה", "בסקילה", "ונאמר", "אביה", "בשריפה", "מה", "אביה", "האמור", "בסקילה", "סקילה", "חמורה", "מסייף", "אף", "אביה", "האמור", "בשריפה", "שריפה", "חמורה", "מסייף"]
def paragraph11 : List String := ["שריפה", "חמורה", "מחנק", "שכן", "ניתנה", "לבת", "כהן", "שזינתה", "ומאי", "חומרא", "כדאמרן"]
def paragraph12 : List String := ["אדרבה", "חנק", "חמור", "שכן", "ניתן", "למכה", "אביו", "ואמו", "ומאי", "חומרא", "שכן", "הוקש", "כבודן", "לכבוד", "המקום"]
def paragraph13 : List String := ["מדאפקיה", "רחמנא", "לנשואה", "בת", "כהן", "מכלל", "נשואה", "בת", "ישראל", "מחנק", "לשריפה", "ש\"מ", "שריפה", "חמורה"]
def paragraph14 : List String := ["סייף", "חמור", "מחנק", "שכן", "ניתן", "לאנשי", "עיר", "הנדחת", "ומאי", "חומרא", "שכן", "ממונם", "אבד"]
def paragraph15 : List String := ["אדרבה", "חנק", "חמור", "שכן", "ניתן", "למכה", "אביו", "ואמו", "ומאי", "חומרא", "שכן", "הוקש", "כו'"]
def paragraph16 : List String := ["אפילו", "הכי", "פושט", "ידו", "בעיקר", "עדיף:"]
def paragraph20 : List String := ["שריפה", "חמורה", "מחנק", "שכן", "ניתנה", "לבת", "כהן", "שזינתה", "ומאי", "חומרא", "כדאמרן"]
def paragraph21 : List String := ["אדרבה", "חנק", "חמור", "שכן", "ניתן", "למכה", "אביו", "ואמו", "ומאי", "חומר'", "שכן", "הוקש", "כבודם", "לכבוד", "המקו'"]
def paragraph22 : List String := ["מדאפקיה", "רחמנא", "לנשואה", "בת", "כהן", "מכלל", "נשואה", "בת", "ישראל", "מחנק", "לשריפה", "ש\"מ", "שריפה", "חמורה"]
def paragraph23 : List String := ["שריפה", "חמורה", "מסייף", "שכן", "ניתנה", "לבת", "כהן", "שזינתה", "ומאי", "חומרא", "כדאמרן"]
def paragraph24 : List String := ["אדרבה", "סייף", "חמור", "שכן", "ניתן", "לאנשי", "עיר", "הנדחת", "ומאי", "חומרא", "שכן", "ממונם", "אבד"]
def paragraph25 : List String := ["אמרת", "וכי", "איזה", "כח", "מרובה", "כח", "המדיח", "או", "כח", "הנידח"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25
def context50ap17 : List String := ["רבי", "שמעון", "אומר", "כו':", "שריפה", "חמורה", "מסקילה", "שכן", "ניתנה", "לבת", "כהן", "שזינתה", "ומאי", "חומרא", "שכן", "מחללת", "את", "אביה"]
def context50bp1 : List String := ["הוי", "אומר", "כח", "המדיח", "וקל", "וחומר", "ומה", "חנק", "שחמור", "מסייף", "שריפה", "חמורה", "ממנו", "סייף", "הקל", "לא", "כ\"ש"]
abbrev rank := BurningVersusStoningSeverity.rank
def stones := 0
def fire := 1
def sword := 2
def strangling := 3
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context50ap17.drop 0).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem betrothal  :
    ((words.drop 0).take 7 = ["קסברי", "רבנן", "נשואה", "יוצאה", "לשריפה", "ולא", "ארוסה"]) ∧
    (rank false fire < rank false stones) := by
  refine ⟨by decide, ?_⟩
  decide

theorem leaders  :
    ((words.drop 14).take 3 = ["סקילה", "חמורה", "מסייף"] ∧
     (words.drop 27).take 7 = ["סייף", "חמור", "שכן", "ניתן", "לאנשי", "עיר", "הנדחת"] ∧
     (words.drop 53).take 4 = ["מדיחי", "עיר", "הנדחת", "בסקילה"]) ∧
    (rank false sword < rank false stones) := by
  refine ⟨by decide, ?_⟩
  decide

theorem ordinaryBetrothal  :
    ((words.drop 57).take 3 = ["סקילה", "חמורה", "מחנק"] ∧
     (words.drop 70).take 7 = ["חנק", "חמור", "שכן", "ניתן", "למכה", "אביו", "ואמו"] ∧
     (words.drop 86).take 7 = ["לארוסה", "בת", "ישראל", "מכלל", "נשואה", "בת", "ישראל"]) ∧
    (rank false strangling < rank false stones) := by
  refine ⟨by decide, ?_⟩
  decide

theorem sharedWord  :
    ((words.drop 98).take 4 = ["שריפה", "חמורה", "מסייף", "שכן"] ∧
     (words.drop 113).take 7 = ["סייף", "חמור", "שכן", "ניתן", "לאנשי", "עיר", "הנדחת"] ∧
     (words.drop 125).take 6 = ["נאמר", "אביה", "בסקילה", "ונאמר", "אביה", "בשריפה"]) ∧
    (rank false sword < rank false stones ∧ rank false sword < rank false fire) := by
  refine ⟨by decide, ?_⟩
  decide

theorem married  :
    ((words.drop 145).take 4 = ["שריפה", "חמורה", "מחנק", "שכן"] ∧
     (words.drop 157).take 7 = ["חנק", "חמור", "שכן", "ניתן", "למכה", "אביו", "ואמו"] ∧
     (words.drop 173).take 7 = ["לנשואה", "בת", "כהן", "מכלל", "נשואה", "בת", "ישראל"]) ∧
    (rank false strangling < rank false fire) := by
  refine ⟨by decide, ?_⟩
  decide

theorem lowerPair  :
    ((words.drop 185).take 3 = ["סייף", "חמור", "מחנק"] ∧
     (words.drop 199).take 7 = ["חנק", "חמור", "שכן", "ניתן", "למכה", "אביו", "ואמו"] ∧
     (words.drop 211).take 5 = ["אפילו", "הכי", "פושט", "ידו", "בעיקר"]) ∧
    (rank false strangling < rank false sword) := by
  refine ⟨by decide, ?_⟩
  decide

theorem convergence (shimon : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 217).take 4 = ["שריפה", "חמורה", "מחנק", "שכן"] ∧
     (words.drop 229).take 7 = ["חנק", "חמור", "שכן", "ניתן", "למכה", "אביו", "ואמו"] ∧
     (words.drop 245).take 7 = ["לנשואה", "בת", "כהן", "מכלל", "נשואה", "בת", "ישראל"]) ∧
    (rank shimon strangling < rank shimon fire) := by
  refine ⟨by decide, ?_⟩
  cases shimon <;> decide

theorem secondRoute  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 257).take 4 = ["שריפה", "חמורה", "מסייף", "שכן"] ∧
     (words.drop 269).take 7 = ["סייף", "חמור", "שכן", "ניתן", "לאנשי", "עיר", "הנדחת"] ∧
     (words.drop 281).take 5 = ["אמרת", "וכי", "איזה", "כח", "מרובה"]) ∧
    (((context50bp1.drop 6).take 7 = ["ומה", "חנק", "שחמור", "מסייף", "שריפה", "חמורה", "ממנו"]) ∧ (rank true sword < rank true fire)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  exact Nat.lt_trans (show rank true sword < rank true strangling by decide) (show rank true strangling < rank true fire by decide)

end Talmud.SeverityComparisonsAcrossTractates
