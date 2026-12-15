import VerifiedTalmud.Catalog
/-! 75b:10–11. The first flag marks testimony partly invalidated, the second that the principle “testimony partly void is entirely void” is held. Sumakhos holds it, so if the theft testimony fell, the testimony of slaughter or sale falls with it. The input is the value of the animal. In the latter clause the Rabbis rule well: the thief pays double and the witnesses pay threefold, one value more than the thief. -/
namespace Talmud.SumakhosAndPartlyVoidTestimony
open Catalog

def paragraph10 : List String := ["אהייא", "קאי", "סומכוס", "אילימא", "ארישא", "לית", "ליה", "לסומכוס", "עדות", "שבטלה", "מקצתה", "בטלה", "כולה"]
def paragraph11 : List String := ["ואלא", "אסיפא", "שפיר", "קאמרי", "רבנן", "הוא", "משלם", "תשלומי", "כפל", "והם", "משלמין", "תשלומי", "שלשה"]

def words : List String := paragraph10 ++ paragraph11
abbrev entirelyVoid (partlyVoid principleHeld : Bool) := partlyVoid && principleHeld
abbrev thiefPays (v : Nat) : Nat := 2 * v
abbrev witnessesPay (v : Nat) : Nat := 3 * v

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 2).take 1 = ["סומכוס"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 5).take 8 = ["לית", "ליה", "לסומכוס", "עדות", "שבטלה", "מקצתה", "בטלה", "כולה"]) ∧
    (entirelyVoid true true = true ∧ entirelyVoid false p = false ∧ entirelyVoid true false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (v : Nat) :
    (inPassage «sumkhos» = true ∧
     (words.drop 18).take 8 = ["הוא", "משלם", "תשלומי", "כפל", "והם", "משלמין", "תשלומי", "שלשה"]) ∧
    (witnessesPay v = thiefPays v + v) := by
  refine ⟨by decide, ?_⟩
  unfold witnessesPay thiefPays
  omega

end Talmud.SumakhosAndPartlyVoidTestimony
