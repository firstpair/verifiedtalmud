import VerifiedTalmud.Catalog
/-! 32a:14–15. The flags mark holding the parchment bare and that the reward in question is for that very act. “Buried bare” cannot be literal, nor loss of all merit. Abaye limits the loss to the merit of that one mitzva; all others remain. -/
namespace Talmud.BuriedBareWithoutThatMitzva
open Catalog

def paragraph14 : List String := ["אמר", "רבי", "פרנך", "אמר", "רבי", "יוחנן", "כל", "האוחז", "ספר", "תורה", "ערום", "נקבר", "ערום", "ערום", "סלקא", "דעתך", "אלא", "אימא", "נקבר", "ערום", "בלא", "מצות"]
def paragraph15 : List String := ["בלא", "מצות", "סלקא", "דעתך", "אלא", "אמר", "אביי", "נקבר", "ערום", "בלא", "אותה", "מצוה"]

def words : List String := paragraph14 ++ paragraph15
abbrev forfeits (holdsBare thatMitzva : Bool) : Bool := holdsBare && thatMitzva
abbrev merits (total lost : Nat) : Nat := total - lost

def inPassage (p : Person) : Bool :=
  if p = «rebbi-parnakh» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "פרנך"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 4 = ["אמר", "רבי", "יוחנן", "כל"]) else
  if p = «abaye» then decide ((words.drop 27).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (h m : Bool) :
    (inPassage «rebbi-parnakh» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 6 = ["כל", "האוחז", "ספר", "תורה", "ערום", "נקבר"]) ∧
    (forfeits h m = true ↔ h = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> decide

theorem consequence (t l : Nat) :
    (inPassage «rebbi-parnakh» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 29).take 5 = ["נקבר", "ערום", "בלא", "אותה", "מצוה"]) ∧
    (l = 1 → t ≥ 1 → merits t l + 1 = t) := by
  refine ⟨by decide, ?_⟩
  unfold merits
  omega

end Talmud.BuriedBareWithoutThatMitzva
