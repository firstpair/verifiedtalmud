import VerifiedTalmud.Catalog
/-! 2:12:1. The flag says whether she refused before him. May marry. -/
namespace Talmud.SageForbadeWife
open Catalog

def words : List String := ["משנה:", "הֶחָכָם", "שֶׁאָסַר", "אֶת", "הָאִשָּׁה", "בְּנֶדֶר", "עַל", "בַּעֲלָהּ", "הֲרֵי", "זֶה", "לֹא", "יִשָּׂאֶנָּה.", "מֵיאֵינָה", "אוֹ", "שֶׁחָלְצָה", "בְּפָנָיו", "יִשָּׂאֶנָּה.", "מִפְּנֵי", "שֶׁהוּא", "בֵּית", "דִּין.", "וְכוּלָּן", "שֶׁהָיוּ", "לָהֶן", "נָשִׁים", "וָמֵתוּ", "מוּתָּרוֹת", "לְהִינָּשֵׂא", "לָהֶן", "וְכוּלָּן", "שֶׁנִּישְּׂאוּ", "לַאֲחֵרִים", "וְנִתְגָּרְשׁוּ", "אוּ", "שֶׁנִּתְאַלְמְנוּ", "מוּתָּרוֹת", "לְהִינָּשֵׂא", "לָהֶם.", "וְכוּלָּן", "מוּתָּרוֹת", "לִיבְנֵיהֶם", "וְלַאֲחֵיהֶם."]

abbrev marry5463 (refused : Bool) : Bool := refused

theorem textualCase  :
    ((words.drop 1).take 11 = ["הֶחָכָם", "שֶׁאָסַר", "אֶת", "הָאִשָּׁה", "בְּנֶדֶר", "עַל", "בַּעֲלָהּ", "הֲרֵי", "זֶה", "לֹא", "יִשָּׂאֶנָּה."]) ∧
    (marry5463 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["מֵיאֵינָה", "אוֹ", "שֶׁחָלְצָה", "בְּפָנָיו", "יִשָּׂאֶנָּה."]) ∧
    (marry5463 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SageForbadeWife
