import VerifiedTalmud.Catalog
/-! 146b:7. The next page distinguishes an express reason from inferred intent. When the donor states the decisive premise, both views can reject the gift once the premise fails. The baraita gives two parallel cases. Each flag indicates the corresponding stated absence of a son or pregnancy has proved mistaken. -/
namespace Talmud.TheExpressReasonForTheGift
open Catalog

def words : List String := ["מאן", "תנא", "להא", "דתנו", "רבנן", "הרי", "שהיה", "חולה", "ומוטל", "במטה", "ואמרו", "לו", "נכסיך", "למי", "ואמר", "להן"]
def context146bp6 : List String := ["ורב", "נחמן", "מאי", "טעמא", "לא", "מוקים", "לה", "כרבי", "שמעון", "שזורי", "שאני", "התם", "דאמר", "כתבו", "ורב", "ששת", "מ\"ט", "לא", "מוקים", "לה", "כרבי", "שמעון", "בן", "מנסיא", "אומדנא", "דמוכח", "שאני"]
def context147ap1 : List String := ["דומה", "שיש", "לי", "בן", "עכשיו", "שאין", "לי", "בן", "נכסי", "לפלוני", "היה", "חולה", "ומוטל", "במטה", "ואמרו", "לו", "נכסיו", "למי", "אמר", "להן", "דומה", "שאשתי", "מעוברת", "עכשיו", "שאין", "אשתי", "מעוברת", "נכסי", "לפלוני", "ונודע", "שיש", "לו", "בן", "או", "שהיתה", "אשתו", "מעוברת", "אין", "מתנתו", "מתנה"]
def context147ap2 : List String := ["לימא", "ר'", "שמעון", "בן", "מנסיא", "היא", "ולא", "רבנן", "אפי'", "תימא", "רבנן", "דומה", "שאני"]


def fails (said acceptsInference son pregnancy : Bool) :=
  (said || acceptsInference) && (son || pregnancy)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-menasya» then decide ((context146bp6.drop 20).take 4 = ["כרבי", "שמעון", "בן", "מנסיא"]) else
  false

theorem statement (s p : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     (context147ap2.drop 11).take 2 = ["דומה", "שאני"] ∧
     (words.drop 0).take 10 = ["מאן", "תנא", "להא", "דתנו", "רבנן", "הרי", "שהיה", "חולה", "ומוטל", "במטה"]) ∧
    (fails true true s p = fails true false s p ∧ fails false true true false ≠ fails false false true false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem discoveries (policy s p : Bool) :
    ((context147ap1.drop 29).take 11 = ["ונודע", "שיש", "לו", "בן", "או", "שהיתה", "אשתו", "מעוברת", "אין", "מתנתו", "מתנה"] ∧
     (words.drop 10).take 6 = ["ואמרו", "לו", "נכסיך", "למי", "ואמר", "להן"]) ∧
    ((fails true policy s p = true ↔ s = true ∨ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases policy <;> cases s <;> cases p <;> decide

end Talmud.TheExpressReasonForTheGift
