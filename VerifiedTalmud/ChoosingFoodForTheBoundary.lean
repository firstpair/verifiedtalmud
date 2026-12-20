import VerifiedTalmud.Catalog
/-! 15a:11, 15a:12. Rami bar Ḥama’s analogy is refined to require loss of validity on exit. The example is edible inside but can be eaten beyond the courtyard. Assume the boundary test has been satisfied. The requirement to leaven would conflict with the restriction that Reish Lakish applies even to the allotted portion. -/
namespace Talmud.ChoosingFoodForTheBoundary
open Catalog

def paragraph11 : List String := ["אטו", "לחמי", "תודה", "בעזרה", "מי", "לא", "מתאכלי", "אלא", "כירושלים", "מה", "ירושלים", "דבר", "הנאכל", "בה", "ויוצא", "ממנה", "נפסל", "אף", "עזרה", "דבר", "הנאכל", "בה", "והיוצא", "ממנה", "נפסל"]
def paragraph12 : List String := ["אי", "מה", "להלן", "חמץ", "אף", "כאן", "חמץ", "ותסברא", "מנחת", "חמץ", "מי", "איכא"]
def context15ap10 : List String := ["אמר", "רמי", "בר", "חמא", "אין", "העזרה", "מתקדשת", "אלא", "בשירי", "מנחה", "מאי", "טעמא", "כירושלים", "מה", "ירושלים", "דבר", "הנאכל", "בה", "מקדשה", "אף", "עזרה", "דבר", "הנאכל", "בה", "מקדשה"]
def context15bp1 : List String := ["וכי", "תימא", "דמחמיץ", "להו", "לשירים", "ומקדש", "בהו", "והכתיב", "(ויקרא", "ו,", "י)", "לא", "תאפה", "חמץ", "חלקם", "ואמר", "ריש", "לקיש", "אפילו", "חלקם", "לא", "תאפה", "חמץ"]
def words : List String := paragraph11 ++ paragraph12

def fits (eaten invalidOutside : Bool) := eaten && invalidOutside

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((context15ap10.drop 0).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context15bp1.drop 15).take 3 = ["ואמר", "ריש", "לקיש"]) else
  false

theorem tooBroad (e x : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (context15ap10.drop 13).take 6 = ["מה", "ירושלים", "דבר", "הנאכל", "בה", "מקדשה"] ∧
     (words.drop 0).take 7 = ["אטו", "לחמי", "תודה", "בעזרה", "מי", "לא", "מתאכלי"] ∧
     (words.drop 22).take 3 = ["והיוצא", "ממנה", "נפסל"]) ∧
    (fits e x ≠ e ↔ e = true ∧ x = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases x <;> decide

theorem notEveryTrait (leavened : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context15bp1.drop 18).take 5 = ["אפילו", "חלקם", "לא", "תאפה", "חמץ"] ∧
     (words.drop 25).take 7 = ["אי", "מה", "להלן", "חמץ", "אף", "כאן", "חמץ"] ∧
     (words.drop 33).take 4 = ["מנחת", "חמץ", "מי", "איכא"]) ∧
    ((fits true true && leavened && !leavened) = false ∧ fits true true = true) := by
  refine ⟨by decide, ?_⟩
  cases leavened <;> decide

end Talmud.ChoosingFoodForTheBoundary
