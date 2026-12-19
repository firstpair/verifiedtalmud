import VerifiedTalmud.Catalog
/-! 1:4:1. Six months. Purim. -/
namespace Talmud.SixMonthsMessengers
open Catalog

def words : List String := ["משנה:", "עַל", "שִׁשָּׁה", "חֳדָשִׁים", "הַשְּׁלוּחִין", "יוֹצְאִין.", "עַל", "נִיסָן", "מִפְּנֵי", "הַפֶּסַח", "וְעַל", "אָב", "מִפְּנֵי", "הַתַּעֲנִית", "וְעַל", "אֱלוּל", "מִפְּנֵי", "רֹאשׁ", "הַשָּׁנָה", "וְעַל", "תִּשְׁרֵי", "מִפְּנֵי", "תַקָּנַת", "הַמּוֹעֲדוֹת", "וְעַל", "כִּסְלֵיו", "מִפְּנֵי", "חֲנוּכָּה", "וְעַל", "אֲדָר", "מִפְּנֵי", "הַפּוּרִים.", "וּכְשֶׁבֵית", "הַמִּקְדָּשׁ", "קַיָים", "יוֹצְאִין", "אַף", "עַל", "אִיָיר", "מִפְּנֵי", "פֶסַח", "קָטָן:"]

abbrev months4562 : Nat := 6

theorem textualCase  :
    ((words.drop 1).take 5 = ["עַל", "שִׁשָּׁה", "חֳדָשִׁים", "הַשְּׁלוּחִין", "יוֹצְאִין."]) ∧
    (months4562 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 4 = ["וְעַל", "אֲדָר", "מִפְּנֵי", "הַפּוּרִים."]) ∧
    (months4562 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixMonthsMessengers
