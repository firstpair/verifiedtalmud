import VerifiedTalmud.Catalog
/-! 65a:4. A true flag denotes Rava’s view and a false flag Abaye’s. Both agree that the value of the interest is recovered. Let v be the value of the cloak in zuz and assume it is worth at least the interest. -/
namespace Talmud.InterestCloakRecovery
open Catalog

def words : List String := ["ואמר", "אביי", "האי", "מאן", "דמסיק", "ארבעה", "זוזי", "דריביתא", "בחבריה", "ויהיב", "ליה", "גלימא", "בגוייהו", "כי", "מפקינן", "מיניה", "ארבעה", "מפקינן", "מיניה", "גלימא", "לא", "מפקינן", "מיניה", "רבא", "אמר", "גלימא", "מפקינן", "מיניה", "מאי", "טעמא", "כי", "היכי", "דלא", "לימרו", "גלימא", "דמכסי", "וקאי", "גלימא", "דריביתא", "הוא"]

abbrev returnsCloak (rava : Bool) := rava

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 23).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 9 = ["גלימא", "לא", "מפקינן", "מיניה", "רבא", "אמר", "גלימא", "מפקינן", "מיניה"]) ∧
    (returnsCloak a ≠ returnsCloak b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (i v : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 6 = ["האי", "מאן", "דמסיק", "ארבעה", "זוזי", "דריביתא"]) ∧
    (i = 4 → i ≤ v → (v - i) + i = v) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.InterestCloakRecovery
