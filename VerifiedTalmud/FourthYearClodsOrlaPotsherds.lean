import VerifiedTalmud.Catalog
/-! 69a:3–5. The first flag marks the owner; the second marks possession. The thief lacks ownership, the owner possession. Kind 1 is a fourth-year vineyard, kind 2 orla. Earth yields benefit, like fourth-year fruit once redeemed; a potsherd yields none, like orla. -/
namespace Talmud.FourthYearClodsOrlaPotsherds
open Catalog

def paragraph3 : List String := ["גופא", "אמר", "רבי", "יוחנן", "גזל", "ולא", "נתייאשו", "הבעלים", "שניהם", "אינן", "יכולים", "להקדיש", "זה", "לפי", "שאינו", "שלו", "וזה", "לפי", "שאינו", "ברשותו", "ומי", "אמר", "ר'", "יוחנן", "הכי", "והא\"ר", "יוחנן", "הלכה", "כסתם", "משנה"]
def paragraph4 : List String := ["ותנן", "כרם", "רבעי", "היו", "מציינין", "אותו", "בקזוזות", "אדמה", "סימנא", "כי", "אדמה", "מה", "אדמה", "איכא", "הנאה", "מינה", "אף", "האי", "נמי", "כי", "מפרקא", "שרי", "לאיתהנויי", "מינה"]
def paragraph5 : List String := ["ושל", "ערלה", "בחרסית", "סימנא", "כחרסית", "מה", "חרסית", "שאין", "הנאה", "מינה", "אף", "האי", "דלית", "ביה", "הנאה", "מיניה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev canConsecrate (owner possessing : Bool) : Bool := owner && possessing
abbrev benefitAfterRedemption (kind : Nat) : Bool := kind == 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 12 = ["שניהם", "אינן", "יכולים", "להקדיש", "זה", "לפי", "שאינו", "שלו", "וזה", "לפי", "שאינו", "ברשותו"]) ∧
    (canConsecrate true false = false ∧ canConsecrate false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 7 = ["כרם", "רבעי", "היו", "מציינין", "אותו", "בקזוזות", "אדמה"] ∧
     (words.drop 54).take 3 = ["ושל", "ערלה", "בחרסית"]) ∧
    (benefitAfterRedemption 1 = true ∧ benefitAfterRedemption 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourthYearClodsOrlaPotsherds
