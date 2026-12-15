import VerifiedTalmud.Catalog
/-! 81a:7–8. Use distinct positions in time. Test only the temporal objection attributed to Ashi. Assume successive marriages and exclude simultaneous events. Hold the remaining priestly marriage conditions fixed. -/
namespace Talmud.RumorBetweenTwoMarriages
open Catalog

def paragraph7 : List String := ["תצא", "והא\"ר", "אשי", "כל", "קלא", "דבתר", "נישואין", "לא", "חיישינן", "ליה"]
def paragraph8 : List String := ["מאי", "תצא", "נמי", "תצא", "משני"]

def words : List String := paragraph7 ++ paragraph8
abbrev earlierRumor (rumor marriage : Nat) := rumor < marriage

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 1 = ["אשי"]) else
  false

theorem textualCase (m r : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 2).take 8 = ["אשי", "כל", "קלא", "דבתר", "נישואין", "לא", "חיישינן", "ליה"]) ∧
    (m < r → ¬ earlierRumor r m) := by
  refine ⟨by decide, ?_⟩
  unfold earlierRumor
  omega

theorem consequence (a b r : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 10).take 5 = ["מאי", "תצא", "נמי", "תצא", "משני"]) ∧
    (a < b → r ≠ a → (¬ earlierRumor r a ∧ earlierRumor r b ↔ a < r ∧ r < b)) := by
  refine ⟨by decide, ?_⟩
  unfold earlierRumor
  omega

end Talmud.RumorBetweenTwoMarriages
