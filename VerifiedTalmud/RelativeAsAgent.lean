import VerifiedTalmud.Catalog
/-! 6:2:2. Relative. Relative agent. -/
namespace Talmud.RelativeAsAgent
open Catalog

def words : List String := ["הלכה:", "הָאִשָּׁה", "שֶׁאָמְרָה", "הִתְקַבֵּל", "לִי", "גִּיטִּי", "כול׳.", "שְׁנַיִם", "שֶׁאָמְרוּ.", "בְּפָנֵינוּ", "אָמְרָה.", "וּשְׁנַיִם", "שֶׁאָמְרוּ.", "בְּפָנֵינוּ", "קִיבֵּל", "וְקָרַע.", "וְהוּא", "מוֹדֶה.", "יִצְטָרֵף", "הַשָּׁלִיחַ.", "תִּיפְתָּר", "שֶׁהָיָה", "קָרוֹב.", "הָדָא", "אָמְרָה", "שֶׁהַקָּרוֹב", "נַעֲשֶׂה", "שָׁלִיחַ."]

abbrev agent5453 : Bool := true

theorem textualCase  :
    ((words.drop 20).take 3 = ["תִּיפְתָּר", "שֶׁהָיָה", "קָרוֹב."]) ∧
    (agent5453 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 5 = ["הָדָא", "אָמְרָה", "שֶׁהַקָּרוֹב", "נַעֲשֶׂה", "שָׁלִיחַ."]) ∧
    (agent5453 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RelativeAsAgent
