import VerifiedTalmud.Catalog
/-! 67a:19. Restrict the scope to the two cases in the teaching and keep its actual-act condition. Represent the text’s proposed explanation by a strict majority in an illustrative population. No empirical assertion is made. -/
namespace Talmud.GrammaticalGenderAndTheScopeOfTheVerse
open Catalog

def words : List String := ["המכשף", "זה", "העושה", "מעשה", "וכו':", "תנו", "רבנן", "מכשפה", "אחד", "האיש", "ואחד", "האשה", "א\"כ", "מה", "ת\"ל", "מכשפה", "מפני", "שרוב", "נשים", "מצויות", "בכשפים"]

abbrev covered (act female : Bool) := act && (female || !female)
abbrev majority (women men : Nat) : Prop := men < women

theorem textualCase (a : Bool) :
    ((words.drop 0).take 4 = ["המכשף", "זה", "העושה", "מעשה"] ∧
     (words.drop 7).take 5 = ["מכשפה", "אחד", "האיש", "ואחד", "האשה"]) ∧
    (covered a true = covered a false ∧ covered a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n : Nat) :
    ((words.drop 16).take 5 = ["מפני", "שרוב", "נשים", "מצויות", "בכשפים"]) ∧
    (0 < n → majority (n+1) n ∧ n ≠ 0) := by
  refine ⟨by decide, ?_⟩
  unfold majority; omega

end Talmud.GrammaticalGenderAndTheScopeOfTheVerse
