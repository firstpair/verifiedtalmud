import VerifiedTalmud.Catalog
/-! 3:5:1. Invalid. The flag says whether Hillel’s view; valid. -/
namespace Talmud.StolenOrDriedEtrog
open Catalog

def words : List String := ["משנה:", "אֶתְרוֹג", "הַגָּזוּל", "וְהַיָּבֵשׁ", "פָּסוּל.", "שֶׁל", "אֲשֵׁירָה", "וְשֶׁל", "עִיר", "הַנִּדַּחַת", "פָּסוּל.", "שֶׁל", "עָרְלָה", "פָּסוּל.", "שֶׁל", "תְּרוּמָה", "טְמֵאָה", "פָּסוּל", "וְשֶׁל", "טְהוֹרָה", "לֹא", "יִטּוֹל", "וְאִם", "נָטַל", "כָּשֵׁר.", "וְשֶׁל", "דְּמַאי", "בֵּית", "שַׁמַּאי", "פּוֹסְלִין.", "וּבֵית", "הִלֵּל", "מַכְשִׁירִין.", "וְשֶׁל", "מַעֲשֵׂר", "שֵׁנִי", "בִּירוּשָׁלַיִם", "לֹא", "יִטּוֹל", "וְאִם", "נָטַל", "כָּשֵׁר:"]

abbrev valid4263 (demaiHillel : Bool) : Bool := demaiHillel

theorem textualCase  :
    ((words.drop 1).take 4 = ["אֶתְרוֹג", "הַגָּזוּל", "וְהַיָּבֵשׁ", "פָּסוּל."]) ∧
    (valid4263 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 8 = ["וְשֶׁל", "דְּמַאי", "בֵּית", "שַׁמַּאי", "פּוֹסְלִין.", "וּבֵית", "הִלֵּל", "מַכְשִׁירִין."]) ∧
    (valid4263 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StolenOrDriedEtrog
