import VerifiedTalmud.Catalog
/-! 8:1:1. The flags record two hairs of puberty, a full lower beard, and that the child is a son. A minor has not come under the commandments, and the verse says a son, not a daughter. -/
namespace Talmud.WhenARebelliousSonIsLiable
open Catalog

def words : List String := ["משנה:", "בֵּן", "סוֹרֵר", "וּמוֹרֶה", "מֵאֵימָתַי", "נַעֲשֶׂה", "בֵן", "סוֹרֵר", "וּמוֹרֶה", "מִשֶּׁיָּבִיא", "שְׁתֵּי", "שְׂעָרוֹת", "וְעַד", "שֶׁיַּקִּיף", "זָקָן", "הַתַּחְתּוֹן", "וְלֹא", "הָעֶלְיוֹן", "אֶלָּא", "שֶׁדִּבְּרוּ", "חֲכָמִים", "בְּלָשׁוֹן", "נְקִיָיה.", "שֶׁנֶּאֱמַר", "כִּי", "יִהְיֶה", "לְאִישׁ", "בֵּן.", "בֵּן", "וְלֹא", "בַת.", "בֵּן", "וְלֹא", "אִישׁ.", "הַקָּטָן", "פָּטוּר", "שֶׁלֹּא", "בָא", "לִכְלָל", "הַמִּצְוֹת:"]

abbrev liable (twoHairs fullBeard isSon : Bool) := twoHairs && !fullBeard && isSon

theorem textualCase (s : Bool) :
    ((words.drop 9).take 7 = ["מִשֶּׁיָּבִיא", "שְׁתֵּי", "שְׂעָרוֹת", "וְעַד", "שֶׁיַּקִּיף", "זָקָן", "הַתַּחְתּוֹן"]) ∧
    (liable true false true = true ∧ liable true true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b s h : Bool) :
    ((words.drop 34).take 5 = ["הַקָּטָן", "פָּטוּר", "שֶׁלֹּא", "בָא", "לִכְלָל"]) ∧
    (liable false b s = false ∧ liable h b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> cases h <;> decide

end Talmud.WhenARebelliousSonIsLiable
