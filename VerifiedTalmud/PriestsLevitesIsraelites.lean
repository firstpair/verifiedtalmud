import VerifiedTalmud.Catalog
/-! 8:5:1. Gives half, takes half. They divide. -/
namespace Talmud.PriestsLevitesIsraelites
open Catalog

def words : List String := ["משנה:", "מִידָּה", "זוּ", "אֲמוּרָה", "בְּכֹהֲנִים", "וּבִלְוִיִּם", "וּבְיִשְׂרָאֵל", "הָיָה", "מַצִּיל", "נוֹתֵן", "מֶחֱצָה", "וְנוֹטֵל", "מֶחֱצָה.", "הָיָה", "מְמוּעָט", "נוֹתֵן", "לִפְנֵיהֶן", "וְהֶן", "מְחַלְּקִין", "בֵּינֵיהֶן."]

abbrev half3907 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 6 = ["הָיָה", "מַצִּיל", "נוֹתֵן", "מֶחֱצָה", "וְנוֹטֵל", "מֶחֱצָה."]) ∧
    (half3907 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["הָיָה", "מְמוּעָט", "נוֹתֵן", "לִפְנֵיהֶן", "וְהֶן", "מְחַלְּקִין", "בֵּינֵיהֶן."]) ∧
    (half3907 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestsLevitesIsraelites
