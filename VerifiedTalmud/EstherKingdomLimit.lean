import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 15b:11. Model the exposition of the king’s offer to Esther in indivisible units. A request must fit the half limit and avoid the separately excluded project. Compare two requests of equal size at the integer half boundary. The second carries the exclusion in this reading. -/
namespace Talmud.EstherKingdomLimit
open Catalog

def words : List String := ["ויאמר", "לה", "המלך", "לאסתר", "המלכה", "מה", "בקשתך", "עד", "חצי", "המלכות", "ותעש", "חצי", "המלכות", "ולא", "כל", "המלכות", "ולא", "דבר", "שחוצץ", "למלכות", "ומאי", "ניהו", "בנין", "בית", "המקדש"]

def withinOffer (whole request : Nat) (excluded : Bool) := 2 * request ≤ whole ∧ excluded = false

def inPassage (p : Person) : Bool :=
  if p = «esther» then decide ((words.drop 3).take 1 = ["לאסתר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ahasuerus» then decide ((words.drop 2).take 1 = ["המלך"]) else
  false

theorem textualCase (w r : Nat) (e : Bool) :
    (participant «ahasuerus» = true) ∧
    ((inPassage «esther» = true ∧
     (words.drop 7).take 4 = ["עד", "חצי", "המלכות", "ותעש"] ∧
     (words.drop 16).take 4 = ["ולא", "דבר", "שחוצץ", "למלכות"]) ∧
    (withinOffer w r e ↔ r ≤ w / 2 ∧ e = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold withinOffer
  cases e <;> simp <;> omega

theorem consequence (w : Nat) :
    (participant «ahasuerus» = true) ∧
    ((inPassage «esther» = true ∧
     (words.drop 11).take 5 = ["חצי", "המלכות", "ולא", "כל", "המלכות"] ∧
     (words.drop 22).take 3 = ["בנין", "בית", "המקדש"]) ∧
    (withinOffer w (w/2) false ∧ ¬ withinOffer w (w/2) true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [withinOffer] <;> omega

end Talmud.EstherKingdomLimit
