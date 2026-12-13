import VerifiedTalmud.Catalog
/-! 41a:19. The sequence of two categories reverses in the analogy. -/
namespace Talmud.SplitAndBroken
open Catalog

def words : List String := ["אמר", "אביי", "אמר", "קרא", "(ויקרא", "כב,", "כב)", "או", "חרוץ", "או", "שבור", "חרוץ", "דומיא", "דשבור", "מה", "שבור", "במקום", "עצם", "אף", "חרוץ", "במקום", "עצם"]

def scriptural (p : Person) := if p = «abaye» then [words[8]!,words[10]!] else []
def inference (p : Person) := if p = «abaye» then [words[15]!,words[19]!] else []
theorem reverse : scriptural «abaye» = ["חרוץ","שבור"] ∧ inference «abaye» = (scriptural «abaye»).reverse := by decide
theorem condition : (words.drop 16).take 2 = words.drop 20 ∧ words.drop 20 = ["במקום","עצם"] ∧
    inference «abaye» ≠ scriptural «abaye» := by decide

end Talmud.SplitAndBroken
