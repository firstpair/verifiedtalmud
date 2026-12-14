import VerifiedTalmud.Catalog
/-! 48a:9–10. Item 0 is the land, item 1 the money he paid. The Gemara answers that Rav Huna does not hold this amoraic statement. The sage who reports it is not linked: the catalog entry for that name mixes several people. The first flag marks a coerced sale; the second applies Rava’s ruling. -/
namespace Talmud.SuspendedAndSold
open Catalog

def paragraph9 : List String := ["ולרב", "ביבי", "דמסיים", "בה", "משמיה", "דרב", "נחמן", "קרקע", "אין", "לו", "מעות", "יש", "לו", "מאי", "איכא", "למימר", "רב", "ביבי", "מימרא", "הוא", "ומימרא", "לרב", "הונא", "לא", "סבירא", "ליה"]
def paragraph10 : List String := ["אמר", "רבא", "הלכתא", "תליוהו", "וזבין", "זביניה", "זביני", "ולא", "אמרן", "אלא"]

def words : List String := paragraph9 ++ paragraph10
abbrev robberKeeps (item : Nat) : Bool := item == 1
abbrev saleValid (coerced ravaRule : Bool) : Bool := !coerced || ravaRule

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 27).take 1 = ["רבא"]) else
  if p = «rav-huna» then decide ((words.drop 22).take 1 = ["הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 1 = ["נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 6 = ["קרקע", "אין", "לו", "מעות", "יש", "לו"]) ∧
    (robberKeeps 0 = false ∧ robberKeeps 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 28).take 5 = ["הלכתא", "תליוהו", "וזבין", "זביניה", "זביני"]) ∧
    (saleValid true true = true ∧ saleValid false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SuspendedAndSold
