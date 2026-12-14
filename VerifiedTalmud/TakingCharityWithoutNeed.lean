import VerifiedTalmud.Catalog
/-! 8:8:15. The first flag says he is in need, the second that he takes. One who takes without need ends up needing people. Rebbi Ḥinena is not named: the catalog lists that spelling under Rabbi Ḥanina bar Ḥama, which is not settled here. He will live to support others from his own. -/
namespace Talmud.TakingCharityWithoutNeed
open Catalog

def words : List String := ["רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "חִנֶּנָּא", "כֵּינִי", "מַתְנִיתָא", "כָּל", "מִי", "שֶׁהוּא", "צָרִיךְ", "לִיטּוֹל", "וְאֵינוֹ", "נוֹטֵל", "הֲרֵי", "זֶה", "שׁוֹפֵךְ", "דָּמִים", "וְאָסוּר", "לְהִתְרָחֵם", "עָלָיו.", "עַל", "נַפְשֵׁיהּ", "לֹא", "חַיֵיס", "עַל", "חוֹרָנִין", "לֹא", "כָּל", "שֶׁכֵּן.", "כָּל", "מִי", "שֶׁאֵינוֹ", "צָרִיךְ", "לִיטּוֹל", "וְנוֹטֵל", "אֵינוֹ", "מֵת", "מִן", "הַזִּקְנָה", "עַד", "שֶיִּצְטָרֵךְ", "לַבִּרְיוֹת.", "וְכָל", "מִי", "שֶׁהוּא", "צָרִיךְ", "לִיטּוֹל", "וְאֵינוֹ", "נוֹטֵל", "אֵינוֹ", "מֵת", "מִן", "הַזִּקְנָה", "עַד", "שֶיְּפָרְנֵס", "לַאֲחֵרִים", "מִשֶּׁלּוֹ", "עַל", "זֶה", "נֶאֱמַר", "בָּרוּךְ", "הַגֶּבֶר", "אֲשֶׁר", "יִבְטַח", "בַּיי", "וְהָיָה", "יי", "מִבְטָחוֹ."]

abbrev endsNeeding (needs takes : Bool) : Bool := !needs && takes
abbrev endsProviding (needs takes : Bool) : Bool := needs && !takes

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 0).take 2 = ["רִבִּי", "אָחָא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha» = true ∧
     (words.drop 36).take 7 = ["אֵינוֹ", "מֵת", "מִן", "הַזִּקְנָה", "עַד", "שֶיִּצְטָרֵךְ", "לַבִּרְיוֹת."]) ∧
    (endsNeeding false true = true ∧ endsNeeding true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 54).take 4 = ["עַד", "שֶיְּפָרְנֵס", "לַאֲחֵרִים", "מִשֶּׁלּוֹ"]) ∧
    (endsProviding a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TakingCharityWithoutNeed
