import VerifiedTalmud.Catalog
/-! 9:1:2. For the small estate introduced above, the first coordinate records maintenance of the daughters. Both readings assign that support identically. The aligned edition gives begging in parentheses and peddling in brackets. Keep the sons’ activities distinct while preserving the same provision for their sisters. -/
namespace Talmud.TwoReadingsAtTheDoorways
open Catalog

def words : List String := ["הלכה:", "מִי", "שֶׁמֵּת", "וְהִנִּיחַ", "בָּנִים", "וּבָנוֹת", "כול׳.", "כֵּינִי", "מַתְנִיתָא.", "הַבָּנוֹת", "יִזּוֹנוּ", "וְהַבָּנִים", "(יִשְׁאֲלוּ)", "[יִסְחָרוּ]", "עַל", "הַפְּתָחִים."]

inductive Reading999 where
  | begging | peddling
  deriving DecidableEq
open Reading999
abbrev arrangement999 (r : Reading999) := (true, r)

theorem textualCase (r : Reading999) :
    ((words.drop 9).take 7 = ["הַבָּנוֹת", "יִזּוֹנוּ", "וְהַבָּנִים", "(יִשְׁאֲלוּ)", "[יִסְחָרוּ]", "עַל", "הַפְּתָחִים."]) ∧
    ((arrangement999 r).1 = true) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence  :
    ((words.drop 12).take 4 = ["(יִשְׁאֲלוּ)", "[יִסְחָרוּ]", "עַל", "הַפְּתָחִים."]) ∧
    ((arrangement999 begging).2 ≠ (arrangement999 peddling).2 ∧ (arrangement999 begging).1 = (arrangement999 peddling).1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsAtTheDoorways
