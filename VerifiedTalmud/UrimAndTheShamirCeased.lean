import VerifiedTalmud.Catalog
/-! 9:13:1. The first flag marks that the earlier prophets died, the second a question put to the Urim; after their death no answer comes. The first flag marks the destruction, the second the shamir; with the Temple destroyed the shamir ceased. -/
namespace Talmud.UrimAndTheShamirCeased
open Catalog

def words : List String := ["משנה:", "מִשֶּׁמֵּתוּ", "נְבִיאִים", "הָרִאשׁוֹנִים", "בָּטְלוּ", "אוּרִים", "וְתוּמִּים.", "מִשֶּׁחָרַב", "בֵּית", "הַמִּקְדָּשׁ", "בָּטַל", "הַשָּׁמִיר", "וְנוֹפֶת", "צוּפִים", "וּפָסְקוּ", "אַנְשֵׁי", "אֲמָנָה", "שֶׁנֶּאֱמַר", "הוֹשִׁיעָה", "יי", "כִּי", "גָמַר", "חָסִיד", "כִּי", "פַסּוּ", "אֱמוּנִים", "מִבְּנֵי", "אָדָם."]

abbrev urimActive (prophetsDied askedUrim : Bool) : Bool := !prophetsDied && askedUrim
abbrev ceased (templeDestroyed shamir : Bool) : Bool := templeDestroyed && shamir

theorem textualCase (a : Bool) :
    ((words.drop 1).take 5 = ["מִשֶּׁמֵּתוּ", "נְבִיאִים", "הָרִאשׁוֹנִים", "בָּטְלוּ", "אוּרִים"]) ∧
    (urimActive true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    ((words.drop 7).take 5 = ["מִשֶּׁחָרַב", "בֵּית", "הַמִּקְדָּשׁ", "בָּטַל", "הַשָּׁמִיר"]) ∧
    (ceased true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.UrimAndTheShamirCeased
