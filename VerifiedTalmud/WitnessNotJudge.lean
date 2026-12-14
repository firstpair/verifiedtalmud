import VerifiedTalmud.Catalog
/-! 90b:13. The flag records that the person witnessed the matter. Only this one disqualification is modeled. -/
namespace Talmud.WitnessNotJudge
open Catalog

def words : List String := ["וסבר", "רבי", "עקיבא", "דאין", "עד", "נעשה", "דיין"]

abbrev mayJudge (witness : Bool) := !witness

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["עקיבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 4 = ["דאין", "עד", "נעשה", "דיין"]) ∧
    (mayJudge w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 3 = ["וסבר", "רבי", "עקיבא"]) ∧
    (mayJudge a = mayJudge b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WitnessNotJudge
