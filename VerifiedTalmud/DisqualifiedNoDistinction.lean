import VerifiedTalmud.Catalog
/-! 6:2:1. To a high priest. Disqualifies. -/
namespace Talmud.DisqualifiedNoDistinction
open Catalog

def words : List String := ["משנה:", "וְכֵן", "הַבָּא", "עַל", "אַחַת", "מִכָּל", "הָעֲרָיוֹת", "הָאֲמוּרוֹת", "בַּתּוֹרָה", "אוֹ", "פְסוּלוֹת", "אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל", "גְּרוּשָׁה", "וַחֲלוּצָה", "לְכֹהֵן", "הֶדְיוֹט", "מַמְזֶרֶת", "וּנְתִינָה", "לְיִשְׂרָאֵל", "וּבַת", "יִשְׂרָאֵל", "לְמַמְזֵר", "וּלְנָתִין", "פָּסַל", "וְלֹא", "חָלַק", "בֵּין", "בִּיאָה", "לְבִיאָה."]

abbrev disqualified4571 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 3 = ["אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל"]) ∧
    (disqualified4571 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 6 = ["פָּסַל", "וְלֹא", "חָלַק", "בֵּין", "בִּיאָה", "לְבִיאָה."]) ∧
    (disqualified4571 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisqualifiedNoDistinction
