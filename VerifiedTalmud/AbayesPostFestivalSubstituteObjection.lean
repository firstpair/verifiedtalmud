import VerifiedTalmud.Catalog
/-! 96b:19. Fix the time after Passover. Track membership in the cited case only. Compare the stated after-festival case with an unrestricted substitute condition. Leave earlier cases undecided. -/
namespace Talmud.AbayesPostFestivalSubstituteObjection
open Catalog

def words : List String := ["איתיביה", "אביי", "אם", "כשב", "מה", "תלמוד", "לומר", "לרבות", "תמורת", "הפסח", "אחר", "הפסח", "שקריבה", "שלמים"]

abbrev challenger := «abaye»
abbrev citedCase (substitute afterFestival : Bool) := substitute && afterFestival

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 10 = ["איתיביה", "אביי", "אם", "כשב", "מה", "תלמוד", "לומר", "לרבות", "תמורת", "הפסח"]) ∧
    (challenger = «abaye» ∧ (citedCase s true = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 6 = ["תמורת", "הפסח", "אחר", "הפסח", "שקריבה", "שלמים"]) ∧
    (citedCase s a ≠ s ↔ s = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.AbayesPostFestivalSubstituteObjection
