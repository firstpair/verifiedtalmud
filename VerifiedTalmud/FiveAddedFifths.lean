import VerifiedTalmud.Catalog
/-! 55b:3. The added fifth is a fifth of the total, that is a quarter of the principal. With a principal of 4k the payment is 5k. The first flag marks robbery of at least a peruta and the second a false oath to the victim. -/
namespace Talmud.FiveAddedFifths
open Catalog

def words : List String := ["מתני׳", "חמשה", "חומשין", "הן", "אלו", "הן", "האוכל", "תרומה", "ותרומת", "מעשר", "ותרומת", "מעשר", "של", "דמאי", "והחלה", "והבכורים", "מוסיף", "חומש", "והפודה", "נטע", "רבעי", "ומעשר", "שני", "שלו", "מוסיף", "חומש", "הפודה", "את", "הקדשו", "מוסיף", "חומש", "הנהנה", "שוה", "פרוטה", "מן", "ההקדש", "מוסיף", "חומש", "והגוזל", "את", "חבירו", "שוה", "פרוטה", "ונשבע", "לו", "מוסיף", "חומש:"]

abbrev total (principal : Nat) : Nat := principal + principal / 4
abbrev addsFifth (robbedPeruta swore : Bool) := robbedPeruta && swore

theorem textualCase (k : Nat) :
    ((words.drop 1).take 5 = ["חמשה", "חומשין", "הן", "אלו", "הן"]) ∧
    (total (4 * k) = 5 * k) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

theorem consequence (r s : Bool) :
    ((words.drop 38).take 9 = ["והגוזל", "את", "חבירו", "שוה", "פרוטה", "ונשבע", "לו", "מוסיף", "חומש:"]) ∧
    (addsFifth r s = true ↔ r = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.FiveAddedFifths
