import VerifiedTalmud.Catalog
/-! 20a:18. The first flag says the month is Nisan or Tishrei, the second that there is a need. Abaye resolves the contradiction: those two months may be sanctified early, the others not. Months are counted from Nisan as 0; Tishrei is 6. Only these two fall under the early sanctification. -/
namespace Talmud.AbayeOnSanctifyingNisanEarly
open Catalog

def words : List String := ["אמר", "אביי", "לא", "קשיא", "הא", "בניסן", "ותשרי", "הא", "בשאר", "ירחי"]

abbrev earlySanctify (nisanOrTishrei need : Bool) : Bool := nisanOrTishrei && need
abbrev special (m : Nat) : Bool := m == 0 || m == 6

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 6 = ["הא", "בניסן", "ותשרי", "הא", "בשאר", "ירחי"]) ∧
    (earlySanctify n true = n ∧ earlySanctify n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["אמר", "אביי", "לא", "קשיא"]) ∧
    (((List.range 12).filter special).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeOnSanctifyingNisanEarly
