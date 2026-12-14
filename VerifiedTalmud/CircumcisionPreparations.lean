import VerifiedTalmud.Catalog
/-! 131b:18. A true flag marks a preparatory act and a false flag circumcision itself. A true flag records that the comparison has been refuted, as the passage says it was. -/
namespace Talmud.CircumcisionPreparations
open Catalog

def words : List String := ["(אמר", "מר)", "מילה", "וכל", "מכשיריה", "דוחין", "את", "השבת", "דברי", "רבי", "אליעזר", "מנא", "ליה", "לר\"א", "הא", "אי", "מכולהו", "גמר", "כדאמרינן", "ועוד", "מה", "להנך"]

abbrev overrides (_preparation : Bool) := true
abbrev derivable (refuted : Bool) := !refuted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 3 = ["דברי", "רבי", "אליעזר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 9 = ["מילה", "וכל", "מכשיריה", "דוחין", "את", "השבת", "דברי", "רבי", "אליעזר"]) ∧
    (overrides p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 7 = ["אי", "מכולהו", "גמר", "כדאמרינן", "ועוד", "מה", "להנך"]) ∧
    (derivable r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CircumcisionPreparations
