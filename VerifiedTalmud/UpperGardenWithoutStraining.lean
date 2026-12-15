import VerifiedTalmud.Catalog
/-! 119a:3. The first flag says the upper owner can stretch out his hand to them, the second that doing so needs strain. Rabbi Shimon (plain ר"ש in the Mishnah, taken as Rabbi Shimon bar Yoḥai) gives him whatever he can reach. The school of Rabbi Yannai adds that he takes only what he reaches without straining himself; what needs strain stays with the owner of the lower garden. -/
namespace Talmud.UpperGardenWithoutStraining
open Catalog

def words : List String := ["אמר", "ר\"ש", "אומר", "כל", "שהעליון", "יכול", "לפשוט", "[וכו']:", "אמרי", "דבי", "רבי", "ינאי", "ובלבד", "שלא", "יאנס"]

abbrev upperOwns (canReach strains : Bool) : Bool := canReach && !strains

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["אמר", "ר\"ש", "אומר"]) else
  if p = «rabbi-yannai» then decide ((words.drop 8).take 4 = ["אמרי", "דבי", "רבי", "ינאי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 3).take 4 = ["כל", "שהעליון", "יכול", "לפשוט"]) ∧
    (upperOwns r false = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 12).take 3 = ["ובלבד", "שלא", "יאנס"]) ∧
    (upperOwns r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.UpperGardenWithoutStraining
