import VerifiedTalmud.Catalog
/-! 124b:1. The number counts Rabbi’s opponents; the flag says the rule is read broadly. On the narrow reading it decides only against a single colleague. Then Rabbi’s view prevails against any number of colleagues; this is the doubt left open. -/
namespace Talmud.RabbisRulingAgainstOneOrMany
open Catalog

def words : List String := ["מספקא", "ליה", "אי", "הלכה", "כרבי", "מחבירו", "ולא", "מחביריו", "או", "הלכה", "כרבי", "מחבירו", "ואפילו", "מחביריו"]

abbrev followRabbi (opponents : Nat) (broadReading : Bool) : Bool := opponents ≤ 1 || broadReading

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 2 = ["כרבי", "מחבירו"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 3).take 5 = ["הלכה", "כרבי", "מחבירו", "ולא", "מחביריו"]) ∧
    (followRabbi 1 false = true ∧ followRabbi 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 6 = ["או", "הלכה", "כרבי", "מחבירו", "ואפילו", "מחביריו"]) ∧
    (followRabbi n true = true) := by
  refine ⟨by decide, ?_⟩
  simp [followRabbi]

end Talmud.RabbisRulingAgainstOneOrMany
