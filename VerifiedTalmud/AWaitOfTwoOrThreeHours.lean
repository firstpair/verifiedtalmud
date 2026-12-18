import VerifiedTalmud.Catalog
import VerifiedTalmud.BlessingForgetting
/-! 29a:1. Shmuel HaKatan composed the blessing at Rabban Gamliel’s request in 28b:23–24. Combine that model’s failed inference to permanent recall with the reported non-removal. Read two or three as the alternative whole-hour durations in the aligned account. No general removal threshold is implied. -/
namespace Talmud.AWaitOfTwoOrThreeHours
open Catalog

def words : List String := ["והשקיף", "בה", "שתים", "ושלש", "שעות", "ולא", "העלוהו"]

abbrev case1623 (hours : Nat) (removed : Bool) := (hours = 2 ∨ hours = 3) ∧ removed = false
abbrev recall1623 := Talmud.BlessingForgetting.test
def inPassage (p : Person) : Bool := [«shmuel-the-little»,«rabban-gamliel»].contains p

theorem textualCase  :
    (inPassage «shmuel-the-little» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 7 = ["והשקיף", "בה", "שתים", "ושלש", "שעות", "ולא", "העלוהו"]) ∧
    (case1623 2 false ∧ ¬ recall1623 «shmuel-the-little» «rabban-gamliel» True True False) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, Talmud.BlessingForgetting.criterion True True trivial⟩

theorem consequence (n : Nat) :
    (inPassage «shmuel-the-little» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 2).take 5 = ["שתים", "ושלש", "שעות", "ולא", "העלוהו"]) ∧
    (case1623 n false → 2 ≤ n ∧ n ≤ 3) := by
  refine ⟨by decide, ?_⟩
  unfold case1623
  omega

end Talmud.AWaitOfTwoOrThreeHours
