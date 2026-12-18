import VerifiedTalmud.Catalog
/-! 6:4:2. Read darkness as the additional time allowed for ceding rights. The corrected reading identifies the House of Hillel. Both schools allow the earlier daylight case. Exchange the two permissions in the counterfactual and test when only the school of Shammai would allow cession. -/
namespace Talmud.NightfallAndTheCorrectedSchool
open Catalog

def words : List String := ["הלכה:", "פיס׳.", "מֵאֵימָתַי", "נוֹתְנִין", "רְשׁוּת.", "בֵּית", "שַׁמַּי", "אוֹמְרִים", "כול׳.", "מֵאֵימָתַי", "נוֹתְנִין", "רְשׁוּת.", "כֵן", "הִיא", "מַתְנִיתָא.", "מֵאֵימָתַי", "מְבַטְּלִין", "רְשׁוּת.", "בֵּית", "שַׁמַּי", "אוֹמְרִים.", "מִבְּעוֹד", "יוֹם.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "מִשֶּׁתֶּחֱשָׁךְ.", "כֵּינִי", "מַתְנִיתָא.", "בֵּית", "(שַׁמַּי)", "[הִלֵּל]", "אוֹמְרִים.", "מִשֶּׁתֶּחֱשָׁךְ.", "דִּלֹ", "כֵן", "הִיא", "מַתְנִיתָא", "מִקּוּלֵּי", "בֵית", "שַׁמַּי", "וּמֵחוּמְרֵי", "בֵית", "הִלֵּל."]

abbrev cede1784 (hillel dark : Bool) := !dark || hillel

theorem textualCase (h d : Bool) :
    ((words.drop 18).take 9 = ["בֵּית", "שַׁמַּי", "אוֹמְרִים.", "מִבְּעוֹד", "יוֹם.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "מִשֶּׁתֶּחֱשָׁךְ."] ∧
     (words.drop 29).take 5 = ["בֵּית", "(שַׁמַּי)", "[הִלֵּל]", "אוֹמְרִים.", "מִשֶּׁתֶּחֱשָׁךְ."]) ∧
    (cede1784 h d ≠ cede1784 (!h) d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 34).take 10 = ["דִּלֹ", "כֵן", "הִיא", "מַתְנִיתָא", "מִקּוּלֵּי", "בֵית", "שַׁמַּי", "וּמֵחוּמְרֵי", "בֵית", "הִלֵּל."]) ∧
    ((cede1784 true d = true ∧ cede1784 false d = false) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NightfallAndTheCorrectedSchool
