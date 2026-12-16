import VerifiedTalmud.Catalog
/-! 1:3:1. A three-handbreadth brick spans six half-units. Its half spans three. For lengthwise placement one handbreadth suffices. Restrict to whole half-units and beams narrower than the tile. -/
namespace Talmud.TheBeamAndTheHalfBrick
open Catalog

def words : List String := ["משנה:", "קוֹרָה", "שֶׁאָמְרוּ", "רְחָבָה", "כְּדֵי", "לְקַבֵּל", "אָרִיחַ", "וְהָאָרִיחַ", "חֲצִי", "לְבֵינָה", "שֶׁל", "שְׁלשָׁה", "טְפָחִים", "דַּיָיהּ", "לַקּוֹרָה", "שֶׁתְּהֵא", "רְחָבָה", "טֶפַח", "כְּדֵי", "לְקַבֵּל", "אָרִיחַ", "לְאוֹרְכּוֹ:"]

abbrev tile373 := 3
abbrev supports373 (width : Nat) := 2 ≤ width

theorem textualCase  :
    ((words.drop 7).take 6 = ["וְהָאָרִיחַ", "חֲצִי", "לְבֵינָה", "שֶׁל", "שְׁלשָׁה", "טְפָחִים"]) ∧
    (2 * tile373 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Nat) :
    ((words.drop 13).take 9 = ["דַּיָיהּ", "לַקּוֹרָה", "שֶׁתְּהֵא", "רְחָבָה", "טֶפַח", "כְּדֵי", "לְקַבֵּל", "אָרִיחַ", "לְאוֹרְכּוֹ:"]) ∧
    (supports373 w ∧ w < tile373 ↔ w = 2) := by
  refine ⟨by decide, ?_⟩
  unfold supports373 tile373
  omega

end Talmud.TheBeamAndTheHalfBrick
