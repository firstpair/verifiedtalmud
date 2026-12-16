import VerifiedTalmud.Catalog
/-! 3:6:1. Limit this timing test to impurity of the offering itself and distinguish sanctification in a vessel. Hold the other listed circumstances absent and vary the woman’s refusal and the husband’s refusal independently. -/
namespace Talmud.ImpurityBeforeAndAfterTheVessel
open Catalog

def words : List String := ["משנה:", "נִטְמֵאת", "מִנְחָתָהּ", "עַד", "שֶׁלֹּא", "קָדְשָׁה", "בַכֶּלִי", "הֲרֵי", "הִיא", "כְּכָל", "הַמְּנָחוֹת", "וְתִיפָּדֶה.", "וְאִם", "מִשֶּׁקָּדְשָׁה", "בַכֶּלִי", "הֲרֵי", "הִיא", "כְּכָל", "הַמְּנָחוֹת", "וְתִישָּׂרֵף.", "וְאֵלּוּ", "שֶׁמִּנְחוֹתֵיהֶן", "נִשְׂרָפוֹת", "הָאוֹמֶרֶת", "טְמֵיאָה", "אֲנִי", "לָךְ", "וְשֶׁבָּאוּ", "לָהּ", "עֵדִים", "שֶׁהִיא", "טְמֵיאָה", "וְהָאוֹמֶרֶת", "אֵינִי", "שׁוֹתָה", "וְשֶׁבַּעֲלָהּ", "אֵינוֹ", "רוֹצֶה", "לְהַשְׁקוֹתָהּ", "וְשֶׁבַּעֲלָהּ", "בָּא", "עָלֶיהָ", "בַדֶּרֶךְ.", "וְכָל", "הַנְּשׂוּאוֹת", "לַכֹּהֲנִים", "מִנְחוֹתֵיהֶן", "נִשְׂרָפוֹת."]

inductive Disposal1210 where
  | redeem | burn
  deriving DecidableEq
open Disposal1210
abbrev impure1210 (sanctified : Bool) := if sanctified then burn else redeem
abbrev burnCases1210 (admits witnesses refuses husbandRefuses relations priest : Bool) := admits || witnesses || refuses || husbandRefuses || relations || priest

theorem textualCase (s : Bool) :
    ((words.drop 1).take 19 = ["נִטְמֵאת", "מִנְחָתָהּ", "עַד", "שֶׁלֹּא", "קָדְשָׁה", "בַכֶּלִי", "הֲרֵי", "הִיא", "כְּכָל", "הַמְּנָחוֹת", "וְתִיפָּדֶה.", "וְאִם", "מִשֶּׁקָּדְשָׁה", "בַכֶּלִי", "הֲרֵי", "הִיא", "כְּכָל", "הַמְּנָחוֹת", "וְתִישָּׂרֵף."]) ∧
    (impure1210 s = redeem ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w h : Bool) :
    ((words.drop 20).take 28 = ["וְאֵלּוּ", "שֶׁמִּנְחוֹתֵיהֶן", "נִשְׂרָפוֹת", "הָאוֹמֶרֶת", "טְמֵיאָה", "אֲנִי", "לָךְ", "וְשֶׁבָּאוּ", "לָהּ", "עֵדִים", "שֶׁהִיא", "טְמֵיאָה", "וְהָאוֹמֶרֶת", "אֵינִי", "שׁוֹתָה", "וְשֶׁבַּעֲלָהּ", "אֵינוֹ", "רוֹצֶה", "לְהַשְׁקוֹתָהּ", "וְשֶׁבַּעֲלָהּ", "בָּא", "עָלֶיהָ", "בַדֶּרֶךְ.", "וְכָל", "הַנְּשׂוּאוֹת", "לַכֹּהֲנִים", "מִנְחוֹתֵיהֶן", "נִשְׂרָפוֹת."]) ∧
    (burnCases1210 false false w h false false = true ↔ w = true ∨ h = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases h <;> decide

end Talmud.ImpurityBeforeAndAfterTheVessel
