import VerifiedTalmud.Catalog
/-! 92b:4. Reuven and Shimon are hypothetical parties. The field is sold without a warranty. Use 93a to complete the sentence. The boundary walk marks possession. Compare a challenge before possession with one after the buyer has assumed the risk. -/
namespace Talmud.AbayeOnTitleChallengesWithoutWarranty
open Catalog

def words : List String := ["אמר", "אביי", "ראובן", "שמכר", "שדה", "לשמעון", "שלא", "באחריות", "ויצאו", "עליו"]

abbrev withdrawal133 (challenge possession : Nat) := challenge < possession

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 8 = ["אמר", "אביי", "ראובן", "שמכר", "שדה", "לשמעון", "שלא", "באחריות"]) ∧
    ((words.drop 2).take 4 = ["ראובן","שמכר","שדה","לשמעון"] ∧ (words.drop 6).take 2 = ["שלא","באחריות"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t p d : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 4 = ["שלא", "באחריות", "ויצאו", "עליו"]) ∧
    (t < p → withdrawal133 t p ∧ ¬ withdrawal133 (p + d) p) := by
  refine ⟨by decide, ?_⟩
  unfold withdrawal133; omega

end Talmud.AbayeOnTitleChallengesWithoutWarranty
