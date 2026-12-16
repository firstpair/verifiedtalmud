import VerifiedTalmud.Catalog
/-! 3:1:1. Fixed marks the first three categories. Changed marks the next three, with early meaning strictly below three years and a day at the specified transition. Within the final list only, distinguish excision from a court death penalty. The latter is absent in the cases under discussion. -/
namespace Talmud.FineAndTheDistinctionBetweenSanctions
open Catalog

def words : List String := ["משנה:", "אֵילוּ", "נְעָרוֹת", "שֶׁיֵּשׁ", "לָהֶן", "קְנָס", "הַבָּא", "עַל", "הַמַּמְזֶרֶת", "וְעַל", "הַנְּתִינָה", "וְעַל", "הַכּוּתִית", "וְהַבָּא", "עַל", "הַגִּיּוֹרֶת", "וְעַל", "הַשְּׁבוּיָה", "וְעַל", "הַשִּׁפְחָה", "שֶׁנִּפְדּוּ", "וְשֶׁנִּתְגַּיְירוּ", "וְשֶׁנִּשְׁתַּחְרְרוּ", "פְּחוּתוֹת", "מִבְּנוֹת", "שָׁלֹשׁ", "שָׁנִים", "וְיוֹם", "אֶחָד.", "הַבָּא", "עַל", "אֲחוֹתוֹ", "וְעַל", "אֲחוֹת", "אָבִיו", "וְעַל", "אֲחוֹת", "אִמּוֹ", "וְעַל", "אֲחוֹת", "אִשְׁתּוֹ", "וְעַל", "אֵשֶׁת", "אָחִיו", "וְעַל", "אֵשֶׁת", "אֲחִי", "אָבִיו", "וְעַל", "הַנִּדָּה", "יֵשׁ", "לָהֶן", "קְנָס", "אַף", "עַל", "פִּי", "שֶׁהֵן", "בְּהִיכָּרֵת", "אֵין", "בָּהֶן", "מִיתַת", "בֵּית", "דִּין."]

abbrev listed1066 (fixed changed early : Bool) := fixed || (changed && early)
abbrev kinFine1066 (listed capital _excision : Bool) := listed && !capital

theorem textualCase (f c : Bool) :
    ((words.drop 6).take 23 = ["הַבָּא", "עַל", "הַמַּמְזֶרֶת", "וְעַל", "הַנְּתִינָה", "וְעַל", "הַכּוּתִית", "וְהַבָּא", "עַל", "הַגִּיּוֹרֶת", "וְעַל", "הַשְּׁבוּיָה", "וְעַל", "הַשִּׁפְחָה", "שֶׁנִּפְדּוּ", "וְשֶׁנִּתְגַּיְירוּ", "וְשֶׁנִּשְׁתַּחְרְרוּ", "פְּחוּתוֹת", "מִבְּנוֹת", "שָׁלֹשׁ", "שָׁנִים", "וְיוֹם", "אֶחָד."]) ∧
    (listed1066 f c true ≠ listed1066 f c false ↔ f = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

theorem consequence (x : Bool) :
    ((words.drop 50).take 13 = ["יֵשׁ", "לָהֶן", "קְנָס", "אַף", "עַל", "פִּי", "שֶׁהֵן", "בְּהִיכָּרֵת", "אֵין", "בָּהֶן", "מִיתַת", "בֵּית", "דִּין."]) ∧
    (kinFine1066 true false x = true ∧ kinFine1066 true false x = kinFine1066 true false (!x)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.FineAndTheDistinctionBetweenSanctions
