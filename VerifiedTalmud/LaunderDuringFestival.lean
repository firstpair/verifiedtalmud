import VerifiedTalmud.Catalog
/-! 3:2:1. These. Returning. -/
namespace Talmud.LaunderDuringFestival
open Catalog

def words : List String := ["משנה:", "וְאֵילּוּ", "מְכַבְּסִין", "בַּמּוֹעֵד", "הַבָּא", "מִמְּדִינַת", "הַיָּם", "וּמִבֵּית", "הַשִּׁבְיָיה.", "וְהַיּוֹצֵא", "מִבֵּית", "הָאֲסוּרִין.", "וְהַמְנוּדֶּה", "שֶׁהִתִּירוּ", "לוֹ", "חֲכָמִים.", "וְכֵן", "מִי", "שֶׁנִּשְׁאַל", "לֶחָכָם", "וְהוּתַּר.", "מִטְפְּחוֹת", "הַיָּדַיִם", "וּמִטְפְּחוֹת", "הַסַּפָּרִים", "וּמִטְפְּחוֹת", "הַסְּפָג", "וְכָל", "הָעוֹלִין", "מִטּוּמְאָה", "לְטַהֲרָה", "הֲרֵי", "אֵילּוּ", "מוּתָּרִין", "וּשְׁאָר", "כָּל", "אָדָם", "אֲסוּרִין:"]

abbrev permitted5391 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 3 = ["וְאֵילּוּ", "מְכַבְּסִין", "בַּמּוֹעֵד"]) ∧
    (permitted5391 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["הַבָּא", "מִמְּדִינַת", "הַיָּם", "וּמִבֵּית", "הַשִּׁבְיָיה."]) ∧
    (permitted5391 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LaunderDuringFestival
