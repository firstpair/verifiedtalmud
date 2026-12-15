import VerifiedTalmud.Catalog
/-! 41b:7–8. The first flag marks a poor leper, the second the wealthy person’s offering. “Law” includes the poor leper who brings the richer offering, so he fulfills his obligation either way. The verse limits the poor offering to one who is poor, so with the poor offering only a poor person fulfills. -/
namespace Talmud.PoorLeperBringsTheRichOffering
open Catalog

def paragraph7 : List String := ["אי", "הכי", "רישא", "נמי", "הא", "רבי", "רחמנא", "תורת", "והתניא", "תורת", "לרבות", "מצורע", "עני", "שהביא", "קרבן", "עשיר", "יכול", "אפילו", "עשיר", "שהביא", "קרבן", "עני", "ת\"ל", "זאת"]
def paragraph8 : List String := ["ונילף", "מינה", "מיעט", "רחמנא", "(ויקרא", "יד,", "כא)", "ואם", "דל", "הוא"]

def words : List String := paragraph7 ++ paragraph8
abbrev fulfills (isPoor bringsRichOffering : Bool) : Bool := bringsRichOffering || isPoor

theorem textualCase (r : Bool) :
    ((words.drop 10).take 6 = ["לרבות", "מצורע", "עני", "שהביא", "קרבן", "עשיר"]) ∧
    (fulfills true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    ((words.drop 31).take 3 = ["ואם", "דל", "הוא"]) ∧
    (fulfills p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PoorLeperBringsTheRichOffering
