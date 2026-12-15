import VerifiedTalmud.Catalog
/-! 26a:8–9. Rabbi Yehuda HaNasi holds that two occurrences establish a presumption, so after two husbands died she would be presumed dangerous to marry. The flag marks Rabbi Yehuda HaNasi’s view. The mishna speaks of death after divorce or divorce after death, which is only one death, so no presumption arises on any view. -/
namespace Talmud.TwoDeathsAsPresumption
open Catalog

def paragraph8 : List String := ["נימא", "מתניתין", "דלא", "כרבי", "דאי", "כרבי", "האמר", "בתרי", "זימני", "הויא", "חזקה"]
def paragraph9 : List String := ["לא", "מיתה", "אגירושין", "וגירושין", "אמיתה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev presumedFatal (deaths : Nat) (followsRebbi : Bool) : Bool := followsRebbi && 2 ≤ deaths

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 2 = ["דלא", "כרבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 6).take 5 = ["האמר", "בתרי", "זימני", "הויא", "חזקה"]) ∧
    (presumedFatal 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 11).take 4 = ["לא", "מיתה", "אגירושין", "וגירושין"]) ∧
    (presumedFatal 1 r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoDeathsAsPresumption
