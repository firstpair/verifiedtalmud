import VerifiedTalmud.Catalog
/-! 9:1:1. Represent the daughter directly and the two granddaughter paths by the intervening child. Count kinship descriptions rather than persons. Each line supplies the same three path types. -/
namespace Talmud.TheSixRelationsUnderOneHeading
open Catalog

def words : List String := ["משנה:", "אֵילּוּ", "הֵן", "הַנִּשְׂרָפִין", "הַבָּא", "עַל", "אִשָּׁה", "וּבִתָּהּ", "וּבַת", "כֹּהֵן", "שֶׁזִּנְּתָה.", "יֵשׁ", "בִּכְלָל", "אִשָּׁה", "וּבִתָּהּ", "בִּתּוֹ", "וּבַת", "בִּתּוֹ", "וּבַת", "בְּנוֹ", "וּבַת", "אִשְׁתּוֹ", "וּבַת", "בִּתָּהּ", "וּבַת", "בְּנָהּ."]

inductive Line where | own | spouse deriving DecidableEq
open Line
inductive Link where | daughter | viaDaughter | viaSon deriving DecidableEq
open Link
abbrev branches (l : Line) := [(l,daughter),(l,viaDaughter),(l,viaSon)]

theorem textualCase  :
    ((words.drop 11).take 9 = ["יֵשׁ", "בִּכְלָל", "אִשָּׁה", "וּבִתָּהּ", "בִּתּוֹ", "וּבַת", "בִּתּוֹ", "וּבַת", "בְּנוֹ"]) ∧
    ((branches own).length = 3 ∧ (branches own).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 6 = ["וּבַת", "אִשְׁתּוֹ", "וּבַת", "בִּתָּהּ", "וּבַת", "בְּנָהּ."]) ∧
    ((branches own ++ branches spouse).length = 6 ∧ (branches own ++ branches spouse).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSixRelationsUnderOneHeading
