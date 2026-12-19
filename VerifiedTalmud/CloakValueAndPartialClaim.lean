import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8a:1, 8a:13, 8a:19. If each piece can clothe a child and has equal positive value, the two pieces together still have positive value. This is a counterexample to total loss only. In the discussion of Rava’s rule the reason given is a risk of quarrel between similarly situated parties. The passage treats that rationale as absent for the mixed pair. In the question to Rav Ashi about Rami bar Ḥama’s proof, an oath on the whole alone creates an incentive to claim half. Requiring the oath for both removes this incentive. -/
namespace Talmud.CloakValueAndPartialClaim
open Catalog

def paragraph1 : List String := ["דחזיא", "לקטנים"]
def paragraph13 : List String := ["וכי", "תימא", "מאי", "שנא", "משני", "חרשין", "דעלמא", "התם", "תקינו", "להו", "רבנן", "דלא", "אתי", "לאנצויי", "הכא", "מימר", "אמר", "פקח", "לא", "קני", "אנא", "אקני"]
def paragraph19 : List String := ["וכי", "תימא", "אי", "במקח", "וממכר", "מאי", "למימרא", "איצטריך", "סלקא", "דעתך", "אמינא", "האי", "דקאמר", "חציה", "שלי", "להוי", "כמשיב", "אבידה", "וליפטר", "קמשמע", "לן", "דהאי", "איערומי", "קא", "מערים", "סבר", "אי", "אמינא", "כולה", "שלי", "בעינא", "אשתבועי", "אימא", "הכי", "דאהוי", "כמשיב", "אבידה", "ואיפטר"]

def words : List String := paragraph1 ++ paragraph13 ++ paragraph19
def context7bp19 : List String := ["ויחלוקו", "נמי", "דאמרן", "לדמי", "דאי", "לא", "תימא", "הכי", "שנים", "אוחזין", "בטלית", "הכי", "נמי", "דפלגי", "הא", "אפסדוה", "הא", "לא", "קשיא"]
def context8ap8 : List String := ["אמר", "רבא", "השתא", "דאמרת", "אמרינן", "מגו", "חרש", "ופקח", "שהגביהו", "מציאה", "מתוך", "שקנה", "חרש", "קנה", "פקח"]
def context8ap14 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרב", "אדא", "לרב", "אשי", "דיוקיה", "דרמי", "בר", "חמא", "מהיכא", "אי", "נימא", "מרישא", "שנים", "אוחזין", "בטלית", "התם", "האי", "קאמר", "כולה", "שלי", "ואנא", "אגבהתה", "כולה", "והאי", "אמר", "כולה", "שלי", "ואנא", "אגבהתה", "כולה"]
def remaining (part : Nat) := part + part
def preventQuarrel (sameStatus : Bool) := sameStatus
def incentive (wholeOath partialOath : Bool) := wholeOath && !partialOath
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context8ap8.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rami-b-hama» then decide ((context8ap14.drop 9).take 4 = ["דיוקיה", "דרמי", "בר", "חמא"]) else
  if p = «rav-aha-b-adda» then decide ((context8ap14.drop 2).take 5 = ["רב", "אחא", "בריה", "דרב", "אדא"]) else
  if p = «rav-ashi» then decide ((context8ap14.drop 7).take 2 = ["לרב", "אשי"]) else
  false

theorem usablePieces (v : Nat) :
    ((words.drop 0).take 2 = ["דחזיא", "לקטנים"]) ∧
    (((context7bp19.drop 13).take 3 = ["דפלגי", "הא", "אפסדוה"]) ∧ (0 < v → 0 < remaining v)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold remaining; omega

theorem bothParties  :
    (inPassage «rava» = true ∧
     (words.drop 9).take 7 = ["התם", "תקינו", "להו", "רבנן", "דלא", "אתי", "לאנצויי"]) ∧
    (preventQuarrel true ≠ preventQuarrel false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem strategicClaim (partialOath : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-aha-b-adda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 39).take 4 = ["להוי", "כמשיב", "אבידה", "וליפטר"] ∧
     (words.drop 45).take 4 = ["דהאי", "איערומי", "קא", "מערים"]) ∧
    (incentive true partialOath = !partialOath) := by
  refine ⟨by decide, ?_⟩
  cases partialOath <;> decide

end Talmud.CloakValueAndPartialClaim
