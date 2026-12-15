import VerifiedTalmud.Catalog
/-! 110b:3. In the two-class comparison, the request rests on the absence of any son. The number of daughters must be positive. A single son suffices to prevent daughters taking first place in this comparison, however many daughters there are. -/
namespace Talmud.TheDaughtersAppealPresupposesNoSon
open Catalog

def words : List String := ["רב", "אחא", "בר", "יעקב", "אמר", "מהכא", "(במדבר", "כז,", "ד)", "למה", "יגרע", "שם", "אבינו", "מתוך", "משפחתו", "כי", "אין", "לו", "בן", "טעמא", "דאין", "לו", "בן", "הא", "יש", "לו", "בן", "בן", "קודם"]

abbrev daughtersFirst (sons daughters : Nat) := decide (sons = 0 ∧ daughters > 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 0).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 9).take 10 = ["למה", "יגרע", "שם", "אבינו", "מתוך", "משפחתו", "כי", "אין", "לו", "בן"]) ∧
    (0 < d → daughtersFirst 0 d = true) := by
  refine ⟨by decide, ?_⟩
  simp [daughtersFirst]

theorem consequence (n d : Nat) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 23).take 6 = ["הא", "יש", "לו", "בן", "בן", "קודם"]) ∧
    (daughtersFirst (n+1) d = false) := by
  refine ⟨by decide, ?_⟩
  simp [daughtersFirst]

end Talmud.TheDaughtersAppealPresupposesNoSon
