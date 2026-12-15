import VerifiedTalmud.Catalog
/-! 16a:10. Leave the numbered namesakes unresolved. The quoted clause sends every great matter to Moses. The gloss shifts attention to the person whose affairs are at issue, explaining referral by status. -/
namespace Talmud.AHighPriestAndAGreatMatter
open Catalog

def words : List String := ["ולא", "את", "כהן", "גדול:", "מנהני", "מילי", "אמר", "רב", "אדא", "בר", "אהבה", "דאמר", "קרא", "(שמות", "יח,", "כב)", "כל", "הדבר", "הגדול", "יביאו", "אליך", "דבריו", "של", "גדול"]

abbrev cited := (words.drop 16).take 5
abbrev interpretation := words.drop 21

theorem textualCase  :
    ((words.drop 0).take 4 = ["ולא", "את", "כהן", "גדול:"] ∧
     (words.drop 6).take 5 = ["אמר", "רב", "אדא", "בר", "אהבה"] ∧
     (words.drop 16).take 5 = ["כל", "הדבר", "הגדול", "יביאו", "אליך"]) ∧
    (cited = ["כל","הדבר","הגדול","יביאו","אליך"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 3 = ["דבריו", "של", "גדול"]) ∧
    (interpretation = ["דבריו","של","גדול"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AHighPriestAndAGreatMatter
