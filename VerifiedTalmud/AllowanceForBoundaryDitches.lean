import VerifiedTalmud.Catalog
/-! 7:4:1. Compare the stated widths after conversion from handbreadths to any common finer unit. The narrower ditch takes half the width of the larger. For a transverse strip, sum the two widths and leave the fence unspecified. This allowance is independent of whether the half-field was designated in the south. -/
namespace Talmud.AllowanceForBoundaryDitches
open Catalog

def words : List String := ["משנה:", "הָאוֹמֵר", "לַחֲבֵירוֹ", "חֲצִי", "שָׂדֶה", "אֲנִי", "מוֹכֵר", "לָךְ", "מְשַׁמְּנִין", "בֵּינֵיהֶן", "וְנוֹטֵל", "חֲצִי", "שָׂדֵהוּ.", "חֶצְיָהּ", "בַּדָּרוֹם", "אֲנִי", "מוֹכֵר", "לָךְ", "מְשַׁמְּנִין", "בֵּינֵיהֶן", "וְנוֹטֵל", "חֶצְיָהּ", "בַּדָּרוֹם.", "וְהוּא", "מְקַבֵּל", "עָלָיו", "מְקוֹם", "הַגָּדֵר", "חֲרִיץ", "וּבֶן", "חֲרִיץ.", "וְכַמָּה", "הוּא", "חֲרִיץ.", "שִׁשָּׁה", "טְפָחִים.", "וּבֶן", "חֲרִיך", "שְׁלֹשָׁה."]

def ditch (unit : Nat) := 6*unit
def narrow (unit : Nat) := 3*unit
def reserve (fence unit : Nat) := fence + ditch unit + narrow unit

theorem textualCase (u : Nat) :
    ((words.drop 31).take 8 = ["וְכַמָּה", "הוּא", "חֲרִיץ.", "שִׁשָּׁה", "טְפָחִים.", "וּבֶן", "חֲרִיך", "שְׁלֹשָׁה."]) ∧
    (ditch u = 2 * narrow u) := by
  refine ⟨by decide, ?_⟩
  unfold ditch narrow
  omega

theorem consequence (f u : Nat) :
    ((words.drop 23).take 8 = ["וְהוּא", "מְקַבֵּל", "עָלָיו", "מְקוֹם", "הַגָּדֵר", "חֲרִיץ", "וּבֶן", "חֲרִיץ."]) ∧
    (reserve f u - f = 9*u) := by
  refine ⟨by decide, ?_⟩
  unfold reserve ditch narrow
  omega

end Talmud.AllowanceForBoundaryDitches
