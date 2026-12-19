import VerifiedTalmud.Catalog
/-! 8:8:3. The flag says whether Beit Hillel. Valid. -/
namespace Talmud.ShammaiDisqualifies
open Catalog

def words : List String := ["הַמְסַלֶּדֶת", "בִּבְנָהּ.", "בֵּית", "שַׁמַּי", "פּוֹסְלִין", "וּבֵית", "הִלֵּל", "מַכְשִׁירִין.", "שְׁתֵּי", "נָשִׁים", "שֶׁהָיוּ", "מְסַלְּדוֹת", "זוֹ", "אֶת", "זוֹ.", "בֵּית", "שַׁמַּי", "פּוֹסְלִין", "וּבֵית", "הִלֵּל", "מַכְשִׁירִין."]

abbrev valid5706 (hillel : Bool) : Bool := hillel

theorem textualCase  :
    ((words.drop 2).take 3 = ["בֵּית", "שַׁמַּי", "פּוֹסְלִין"]) ∧
    (valid5706 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["וּבֵית", "הִלֵּל", "מַכְשִׁירִין."]) ∧
    (valid5706 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShammaiDisqualifies
