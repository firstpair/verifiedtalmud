import VerifiedTalmud.Catalog
/-! 54b:4–5. Read the starting form and resulting plural directly from the exposition, preserving the written yod. This tests the linguistic objection without resolving the legal question by itself. -/
namespace Talmud.MovingTheVavInTheTwoFifths
open Catalog

def paragraph4 : List String := ["גבי", "הקדש", "כתיב", "(ויקרא", "כז,", "טו)", "ואם", "המקדיש", "יגאל", "את", "ביתו", "ויסף", "חמישית", "כסף", "ערכך", "ותנן", "הפודה", "את", "הקדשו", "מוסיף", "חומש", "חומשא", "תנן", "חומשא", "דחומשא", "לא", "תנן", "מאי", "גבי", "תרומה", "כתיב", "ויסף", "גבי", "קדש", "נמי", "הא", "כתיב", "ויסף"]
def paragraph5 : List String := ["או", "דלמא", "גבי", "תרומה", "כתיב", "ויסף", "אי", "שקלת", "ליה", "לוי\"ו", "דויסף", "ושדית", "ליה", "על", "חמישיתו", "הוה", "ליה", "חמישיתיו", "גבי", "הקדש", "כתיב", "ויסף", "חמישית", "אע\"ג", "דכי", "שקלת", "ליה", "לוי\"ו", "דויסף", "ושדית", "ליה", "על", "חמישית", "סוף", "סוף", "הוה", "ליה", "חמישיתו"]

def words : List String := paragraph4 ++ paragraph5
abbrev shift54 (i j : Nat) := (paragraph5[i]?, paragraph5[j]?)

theorem textualCase  :
    ((words.drop 21).take 6 = ["חומשא", "תנן", "חומשא", "דחומשא", "לא", "תנן"] ∧
     (words.drop 49).take 7 = ["ושדית", "ליה", "על", "חמישיתו", "הוה", "ליה", "חמישיתיו"]) ∧
    (shift54 14 17 = (some "חמישיתו", some "חמישיתיו")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 67).take 9 = ["ושדית", "ליה", "על", "חמישית", "סוף", "סוף", "הוה", "ליה", "חמישיתו"]) ∧
    (shift54 32 37 = (some "חמישית", some "חמישיתו") ∧ (shift54 32 37).2 ≠ (shift54 14 17).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MovingTheVavInTheTwoFifths
