import VerifiedTalmud.Catalog
/-! 7:5:1. Compare the final six Hebrew tokens of this historical legal list. The last three together form the single expression for the rebellious son. Count the three preceding single-word entries and one three-word expression. Reverse order in the extraction affects no count. -/
namespace Talmud.TheClosingEntriesOfTheSanhedrinList
open Catalog

def words : List String := ["משנה:", "אֵילּוּ", "הֵן", "הַנִּסְקָלִין.", "הַבָּא", "עַל", "הָאֵם", "וְעַל", "אֵשֶׁת", "אָב", "וְעַל", "הַכַּלָּה", "וְעַל", "הַזָּכָר", "וְעַל", "הַבְּהֵמָה", "וְהָאִשָּׁה", "הַמְבִיאָה", "עָלֶיהָ", "אֶת", "הַבְּהֵמָה", "וְהַמְגַדֵּף", "וְהָעוֹבֵד", "עֲבוֹדָה", "זָרָה", "וְהַנּוֹתֵן", "מִזַּרְעוֹ", "לַמֹּלֶךְ", "וּבַעַל", "אוֹב", "וְיִדְּעוֹנִי", "וְהַמְחַלֵּל", "אֶת", "הַשַּׁבָּת", "וְהַמְקַלֵּל", "אָבִיו", "וְאִמּוֹ", "וְהַבָּא", "עַל", "נַעֲרָה", "הַמְאוֹרָסָה", "וְהַמֵּסִית", "וְהַמַּדִּיחַ", "וְהַמְכַשֵּׁף", "וּבֵן", "סוֹרֵר", "וּמוֹרֶה."]

abbrev final1170 := words.reverse.take 6
abbrev closing1170 := words.reverse.take 3

theorem textualCase  :
    ((words.drop 41).take 6 = ["וְהַמֵּסִית", "וְהַמַּדִּיחַ", "וְהַמְכַשֵּׁף", "וּבֵן", "סוֹרֵר", "וּמוֹרֶה."]) ∧
    (final1170.length = 6 ∧ closing1170.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 44).take 3 = ["וּבֵן", "סוֹרֵר", "וּמוֹרֶה."]) ∧
    (final1170.length - closing1170.length + 1 = 4 ∧ final1170.length ≠ 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheClosingEntriesOfTheSanhedrinList
