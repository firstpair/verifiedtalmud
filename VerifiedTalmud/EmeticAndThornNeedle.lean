import VerifiedTalmud.Catalog
/-! 123b:1–2. An emetic is not taken except as a cure, so it is forbidden; here the act is usual, so it is permitted. The flags mark a curative act and ordinary use. A sewing needle may be moved to remove a thorn, a usual use of the needle; Rav Naḥman answers that there the thorn is visible, here it is not. -/
namespace Talmud.EmeticAndThornNeedle
open Catalog

def paragraph1 : List String := ["אפיקטויזין", "בשבת", "ורב", "ששת", "התם", "לאו", "אורחיה", "הכא", "אורחיה"]
def paragraph2 : List String := ["אמר", "רב", "ששת", "מנא", "אמינא", "לה", "דתנן", "מחט", "של", "יד", "ליטול", "בה", "את", "הקוץ", "ורב", "נחמן", "התם", "פקיד", "הכא", "לא", "פקיד:"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted (curative usualUse : Bool) : Bool := !curative || usualUse

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 2 = ["ורב", "ששת"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 23).take 2 = ["ורב", "נחמן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 5 = ["התם", "לאו", "אורחיה", "הכא", "אורחיה"]) ∧
    (permitted true false = false ∧ permitted c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c u : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 7 = ["מחט", "של", "יד", "ליטול", "בה", "את", "הקוץ"]) ∧
    (permitted c true = true ∧ permitted false u = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases u <;> decide

end Talmud.EmeticAndThornNeedle
