import VerifiedTalmud.Catalog
/-! 7a:23–24. He performs no action, and a sin offering is for one who acts unwittingly. The first flag says the sin involves an action, the second that it carries karet. He lists the necromancer, whose sin involves an action, but not the sorcerer, whose sin does not; so the blasphemer too should be excluded. -/
namespace Talmud.NoOfferingWithoutAnAction
open Catalog

def paragraph23 : List String := ["וחכמים", "אומרים", "אף", "המגדף", "כו':", "מאי", "אף", "המגדף", "שאין", "בו", "מעשה"]
def paragraph24 : List String := ["רבנן", "שמעו", "לר'", "עקיבא", "דתני", "בעל", "אוב", "ולא", "תני", "ידעוני", "אמרו", "ליה", "מאי", "שנא", "דלא", "מייתי", "קרבן", "משום", "דלית", "ביה", "מעשה", "מגדף", "נמי", "לית", "ביה", "מעשה"]

def words : List String := paragraph23 ++ paragraph24
abbrev bringsOffering (hasAction karet : Bool) : Bool := hasAction && karet

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 13).take 2 = ["לר'", "עקיבא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 6 = ["מאי", "אף", "המגדף", "שאין", "בו", "מעשה"]) ∧
    (bringsOffering false k = false ∧ bringsOffering true true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 6 = ["דתני", "בעל", "אוב", "ולא", "תני", "ידעוני"]) ∧
    (bringsOffering true true = true ∧ bringsOffering false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.NoOfferingWithoutAnAction
