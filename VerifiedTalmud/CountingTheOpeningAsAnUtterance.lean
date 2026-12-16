import VerifiedTalmud.Catalog
/-! 32a:19. The passage counts nine occurrences, leaving one place in the proposed total of ten. The creation of the heavens by the divine word supports counting the opening of Genesis as an utterance too. -/
namespace Talmud.CountingTheOpeningAsAnUtterance
open Catalog

def words : List String := ["(ויאמר)", "דבראשית", "ט'", "הוו", "בראשית", "נמי", "מאמר", "הוא", "דכתיב", "(תהלים", "לג,", "ו)", "בדבר", "ה'", "שמים", "נעשו:"]

abbrev words356 (includeOpening : Bool) := 9 + includeOpening.toNat

theorem textualCase  :
    ((words.drop 0).take 4 = ["(ויאמר)", "דבראשית", "ט'", "הוו"]) ∧
    (10 - words356 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 4).take 4 = ["בראשית", "נמי", "מאמר", "הוא"] ∧
     (words.drop 12).take 4 = ["בדבר", "ה'", "שמים", "נעשו:"]) ∧
    (words356 b = 10 ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CountingTheOpeningAsAnUtterance
