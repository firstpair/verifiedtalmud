import VerifiedTalmud.Catalog
/-! 6a:24. Measure incense in equal value units. After transferring sanctity to money, a portion equal to the wages passes to the artisans. Assume enough stock for the payment. Chamber funds buy back precisely the portion that left. -/
namespace Talmud.TheRepurchaseOfSurplusIncense
open Catalog

def words : List String := ["כדתניא", "מותר", "הקטרת", "מה", "היו", "עושין", "בה", "מפרישין", "(ממנה)", "שכר", "האומנין", "ומחללין", "אותה", "על", "מעות", "האומנין", "ונותנין", "אותן", "לאומנין", "בשכרן", "וחוזרין", "ולוקחין", "אותה", "מתרומת", "הלשכה"]

abbrev inventory348 (stock wage bought : Nat) := stock - wage + bought

theorem textualCase (w s : Nat) :
    ((words.drop 7).take 4 = ["מפרישין", "(ממנה)", "שכר", "האומנין"] ∧
     (words.drop 11).take 9 = ["ומחללין", "אותה", "על", "מעות", "האומנין", "ונותנין", "אותן", "לאומנין", "בשכרן"]) ∧
    (w ≤ s → inventory348 s w 0 + w = s) := by
  refine ⟨by decide, ?_⟩
  unfold inventory348
  omega

theorem consequence (w s b : Nat) :
    ((words.drop 20).take 5 = ["וחוזרין", "ולוקחין", "אותה", "מתרומת", "הלשכה"]) ∧
    (w ≤ s → (inventory348 s w b = s ↔ b = w)) := by
  refine ⟨by decide, ?_⟩
  unfold inventory348
  omega

end Talmud.TheRepurchaseOfSurplusIncense
