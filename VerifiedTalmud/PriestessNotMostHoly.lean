import VerifiedTalmud.Catalog
/-! 3:7:5. The flag says whether male; eats. Every male. -/
namespace Talmud.PriestessNotMostHoly
open Catalog

def words : List String := ["כֹּהֵן", "אוֹכֵל", "בְּקָדְשֵׁי", "הַקָּדָשִׁים", "וְאֵין", "כֹּהֶנֶת", "אוֹכֶלֶת", "בְּקָדְשֵׁי", "הַקָּדָשִׁים.", "דִּכְתִיב", "כָּל", "זָכָר", "בַּכֹּהֲנִים", "יֹאכֲלֶנּוּ."]

abbrev eats4984 (male : Bool) : Bool := male

theorem textualCase  :
    ((words.drop 0).take 4 = ["כֹּהֵן", "אוֹכֵל", "בְּקָדְשֵׁי", "הַקָּדָשִׁים"]) ∧
    (eats4984 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["דִּכְתִיב", "כָּל", "זָכָר", "בַּכֹּהֲנִים", "יֹאכֲלֶנּוּ."]) ∧
    (eats4984 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestessNotMostHoly
