import VerifiedTalmud.Catalog
/-! 4:3:1. The flag says whether it might congeal. The inner burned ones. -/
namespace Talmud.StirredSoItWillNotCongeal
open Catalog

def words : List String := ["משנה:", "שְׁחָטוֹ", "וְקִיבֵּל", "בַּמִּזְרָק", "אֶת", "דָּמוֹ", "נְתָנוֹ", "לְמִי", "שֶׁהוּא", "מְמָרֵס", "בּוֹ", "עַל", "הָרוֹבֶד", "הָרְבִיעִי", "שֶׁבַּהֵיכָל", "כְּדֵי", "שֶׁלֹּא", "יִקָּרֵשׁ.", "נָטַל", "אֶת", "הַמַּחְתָּה", "וְעָלָה", "לְרֹאשׁ", "הַמִּזְבֵּחַ", "וּפִנָּה", "גֶחָלִים", "אֵילָךְ", "וְאֵילָךְ", "וְחַתָּה", "מִן", "הַמְעוּכָּלוֹת", "הַפְּנִימִיּוֹת", "וְיָרַד", "וְהִנִּיחָהּ", "עַל", "הָרוֹבֶד", "הָרְבִיעִי", "שֶׁבָּעֲזָרָה:"]

abbrev stirred3053 (congealRisk : Bool) : Bool := congealRisk

theorem textualCase  :
    ((words.drop 6).take 12 = ["נְתָנוֹ", "לְמִי", "שֶׁהוּא", "מְמָרֵס", "בּוֹ", "עַל", "הָרוֹבֶד", "הָרְבִיעִי", "שֶׁבַּהֵיכָל", "כְּדֵי", "שֶׁלֹּא", "יִקָּרֵשׁ."]) ∧
    (stirred3053 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 4 = ["וְחַתָּה", "מִן", "הַמְעוּכָּלוֹת", "הַפְּנִימִיּוֹת"]) ∧
    (stirred3053 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StirredSoItWillNotCongeal
