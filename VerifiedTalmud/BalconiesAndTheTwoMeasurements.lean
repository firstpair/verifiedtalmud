import VerifiedTalmud.Catalog
/-! 11:2:1. Use aligned for the second arrangement in the mishna and false for the facing balconies. The Levite comparison supplies the distinction between the acts. Use whole handbreadths. Width is held fixed and both bounds are inclusive for the rock or cistern rim. -/
namespace Talmud.BalconiesAndTheTwoMeasurements
open Catalog

def words : List String := ["משנה:", "כֵּיצַד", "שְׁנֵי", "גְזוּזְטְרָאוֹת", "זוֹ", "כְנֶגֶד", "זוֹ", "בִּרְשׁוּת", "הָרַבִּים", "הַמּוֹשִׁיט", "וְהַזּוֹרֵק", "מִזּוֹ", "לָזוֹ", "פָּטוּר.", "הָיוּ", "שְׁנֵיהֶן", "בִּדְיַיְטִי", "אַחַת", "הַמּוֹשִׁיט", "חַיָיב", "וְהַזּוֹרֵק", "פָּטוּר", "שֶׁכָּךְ", "הָיְתָה", "עֲבוֹדַת", "הַלְוִיִּם.", "שְׁתֵּי", "עֲגָלוֹת", "זוֹ", "אַחַר", "זוֹ", "בִּרְשׁוּת", "הָרַבִּים", "מוֹשִׁיטִין", "אֶת", "הַקְּרָשִׁין", "מִזּוֹ", "לָזוֹ", "אֲבָל", "לֹא", "זוֹרְקִין.", "חוּלְיַת", "הַבּוֹר", "וְהַסֶּלַע", "שֶׁהֵן", "גְּבוֹהִין", "עֲשָׂרָה", "וּרְחָבִין", "אַרְבָּעָה", "הַנּוֹטֵל", "מֵהֶן", "וְהַנּוֹתֵן", "עַל", "גַּבָּן", "חַיָיב", "פָּחוֹת", "מִיכֵּן", "פָּטוּר:"]

abbrev balcony1184 (aligned hand : Bool) := aligned && hand
abbrev raised1184 (height width : Nat) := 10 ≤ height ∧ 4 ≤ width

theorem textualCase (a : Bool) :
    ((words.drop 9).take 5 = ["הַמּוֹשִׁיט", "וְהַזּוֹרֵק", "מִזּוֹ", "לָזוֹ", "פָּטוּר."] ∧
     (words.drop 14).take 12 = ["הָיוּ", "שְׁנֵיהֶן", "בִּדְיַיְטִי", "אַחַת", "הַמּוֹשִׁיט", "חַיָיב", "וְהַזּוֹרֵק", "פָּטוּר", "שֶׁכָּךְ", "הָיְתָה", "עֲבוֹדַת", "הַלְוִיִּם."]) ∧
    (balcony1184 a true ≠ balcony1184 a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (h w : Nat) :
    ((words.drop 41).take 17 = ["חוּלְיַת", "הַבּוֹר", "וְהַסֶּלַע", "שֶׁהֵן", "גְּבוֹהִין", "עֲשָׂרָה", "וּרְחָבִין", "אַרְבָּעָה", "הַנּוֹטֵל", "מֵהֶן", "וְהַנּוֹתֵן", "עַל", "גַּבָּן", "חַיָיב", "פָּחוֹת", "מִיכֵּן", "פָּטוּר:"]) ∧
    (¬ raised1184 h w ∧ raised1184 (h+1) w ↔ h = 9 ∧ 4 ≤ w) := by
  refine ⟨by decide, ?_⟩
  unfold raised1184
  omega

end Talmud.BalconiesAndTheTwoMeasurements
