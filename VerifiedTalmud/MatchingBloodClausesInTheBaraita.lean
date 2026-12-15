import VerifiedTalmud.Catalog
import VerifiedTalmud.ComesToTeachAndIsTaught
/-! 54a:3. Treat the repeated expression as the licensed verbal analogy. Track only whether this argument fixes the legal category. Fix the source category given in the baraita and vary whether the comparison is available. -/
namespace Talmud.MatchingBloodClausesInTheBaraita
open Catalog

def words : List String := ["מות", "יומתו", "בסקילה", "אתה", "אומר", "בסקילה", "או", "אינו", "אלא", "באחת", "מכל", "מיתות", "האמורות", "בתורה", "נאמר", "כאן", "דמיהם", "בם", "ונאמר", "באוב", "וידעוני", "דמיהם", "בם", "מה", "להלן", "בסקילה", "אף", "כאן", "בסקילה"]

abbrev determined (matching sourceSpecified : Bool) := matching && sourceSpecified

abbrev parallelWords := (words.drop 0).take 29

theorem textualCase (s : Bool) :
    ((words.drop 6).take 8 = ["או", "אינו", "אלא", "באחת", "מכל", "מיתות", "האמורות", "בתורה"] ∧
     (words.drop 14).take 9 = ["נאמר", "כאן", "דמיהם", "בם", "ונאמר", "באוב", "וידעוני", "דמיהם", "בם"] ∧
     parallelWords = ((Talmud.ComesToTeachAndIsTaught.paragraph31).drop 0).take 29) ∧
    (determined true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    ((words.drop 23).take 6 = ["מה", "להלן", "בסקילה", "אף", "כאן", "בסקילה"]) ∧
    (determined m true = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MatchingBloodClausesInTheBaraita
