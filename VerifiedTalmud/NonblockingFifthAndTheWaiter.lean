import VerifiedTalmud.Catalog
/-! 47b:2–3. Model eligibility for the meal group only. Leave the outstanding payment duty separate. The eating flag means consumption of at least an olive-bulk. Compare the rejected condition with the ruling. -/
namespace Talmud.NonblockingFifthAndTheWaiter
open Catalog

def paragraph2 : List String := ["מעשר", "שני", "והקדש", "שנפדו:", "פשיטא", "הב\"ע", "כגון", "שנתן", "את", "הקרן", "ולא", "נתן", "את", "החומש", "והא", "קמ\"ל", "דאין", "חומש", "מעכב:"]
def paragraph3 : List String := ["השמש", "שאכל", "כזית:", "פשיטא", "מהו", "דתימא", "שמש", "לא", "קבע", "קמ\"ל:"]

def words : List String := paragraph2 ++ paragraph3
abbrev redemptionTest (principal fifth requireFifth : Bool) := principal && (fifth || !requireFifth)
abbrev waiterTest (ate settled requireSettled : Bool) := ate && (settled || !requireSettled)

theorem textualCase (p f : Bool) :
    ((words.drop 7).take 7 = ["שנתן", "את", "הקרן", "ולא", "נתן", "את", "החומש"] ∧
     (words.drop 16).take 3 = ["דאין", "חומש", "מעכב:"]) ∧
    (redemptionTest p f true ≠ redemptionTest p f false ↔ p = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

theorem consequence (a s : Bool) :
    ((words.drop 19).take 3 = ["השמש", "שאכל", "כזית:"] ∧
     (words.drop 23).take 6 = ["מהו", "דתימא", "שמש", "לא", "קבע", "קמ\"ל:"]) ∧
    (waiterTest a s true ≠ waiterTest a s false ↔ a = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.NonblockingFifthAndTheWaiter
