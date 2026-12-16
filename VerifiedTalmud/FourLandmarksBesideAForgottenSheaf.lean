import VerifiedTalmud.Catalog
/-! 6:2:1. Assume the sheaf has been forgotten and is beside one of the four enumerated landmarks. No conclusion is made for a sheaf elsewhere. The House of Shammai excludes the sheaf throughout and the House of Hillel includes it throughout. -/
namespace Talmud.FourLandmarksBesideAForgottenSheaf
open Catalog

def words : List String := ["משנה:", "הָעוֹמֶר", "שֶׁהוּא", "סָמוּךְ", "לְגָפָא", "וּלְגָדִישׁ", "וּלְבָקָר", "וּלְכֵלִים", "וּשְׁכָחוֹ", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "אֵינוֹ", "שִׁכְחָה.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "שִׁכְחָה."]

inductive Landmark1147 where
  | enclosure | stack | cattle | vessels
  deriving DecidableEq
open Landmark1147
def counts1147 (hillel : Bool) (_place : Landmark1147) := hillel

theorem textualCase (h : Bool) (a b : Landmark1147) :
    ((words.drop 1).take 17 = ["הָעוֹמֶר", "שֶׁהוּא", "סָמוּךְ", "לְגָפָא", "וּלְגָדִישׁ", "וּלְבָקָר", "וּלְכֵלִים", "וּשְׁכָחוֹ", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "אֵינוֹ", "שִׁכְחָה.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "שִׁכְחָה."]) ∧
    (counts1147 h a = counts1147 h b) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (a b : Landmark1147) :
    ((words.drop 9).take 9 = ["בֵּית", "שַׁמַּאי", "אוֹמְרִים", "אֵינוֹ", "שִׁכְחָה.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "שִׁכְחָה."]) ∧
    (counts1147 false a ≠ counts1147 true b) := by
  refine ⟨by decide, ?_⟩
  simp [counts1147]

end Talmud.FourLandmarksBesideAForgottenSheaf
