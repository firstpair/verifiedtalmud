import VerifiedTalmud.Catalog
/-! 11:5:1. Treat the two grounds of false prophecy as separate textual descriptions. Limit the test to the five descriptions modeled here. The single supporting verse covers three distinct descriptions, including disregarding another prophet. -/
namespace Talmud.ProphecyAndTheClosingHeavenlyCategory
open Catalog

def words : List String := ["משנה:", "וּנְבִיא", "הַשֶּׁקֶר", "וְהַמִּתְנַבֵּא", "עַל", "מַה", "שֶׁלֹּא", "שָׁמַע", "וּמַה", "שֶׁלֹּא", "נֶאֱמַר", "לוֹ.", "אֲבָל", "הַכּוֹבֵשׁ", "אֶת", "נְבוּאָתוֹ", "וְהַמְוַותֵּר", "עַל", "דִּבְרֵי", "נָבִיא", "וְנָבִיא", "שֶׁעָבַר", "עַל", "דִּבְרֵי", "עַצְמוֹ", "מִיתָתוֹ", "בִּידֵי", "שָׁמַיִם", "שֶׁנֶּאֱמַר", "אָנֹכִי", "אֶדְרוֹשׁ", "מֵעִמּוֹ:"]

inductive Conduct1175 where
  | unheard | unaddressed | suppress | disregard | violateOwn
  deriving DecidableEq
open Conduct1175
abbrev heavenly1175 := [suppress,disregard,violateOwn]

theorem textualCase (c : Conduct1175) :
    ((words.drop 1).take 11 = ["וּנְבִיא", "הַשֶּׁקֶר", "וְהַמִּתְנַבֵּא", "עַל", "מַה", "שֶׁלֹּא", "שָׁמַע", "וּמַה", "שֶׁלֹּא", "נֶאֱמַר", "לוֹ."] ∧
     (words.drop 12).take 16 = ["אֲבָל", "הַכּוֹבֵשׁ", "אֶת", "נְבוּאָתוֹ", "וְהַמְוַותֵּר", "עַל", "דִּבְרֵי", "נָבִיא", "וְנָבִיא", "שֶׁעָבַר", "עַל", "דִּבְרֵי", "עַצְמוֹ", "מִיתָתוֹ", "בִּידֵי", "שָׁמַיִם"]) ∧
    (c ∉ heavenly1175 ↔ c = unheard ∨ c = unaddressed) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 13).take 19 = ["הַכּוֹבֵשׁ", "אֶת", "נְבוּאָתוֹ", "וְהַמְוַותֵּר", "עַל", "דִּבְרֵי", "נָבִיא", "וְנָבִיא", "שֶׁעָבַר", "עַל", "דִּבְרֵי", "עַצְמוֹ", "מִיתָתוֹ", "בִּידֵי", "שָׁמַיִם", "שֶׁנֶּאֱמַר", "אָנֹכִי", "אֶדְרוֹשׁ", "מֵעִמּוֹ:"]) ∧
    (heavenly1175.Nodup ∧ heavenly1175.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProphecyAndTheClosingHeavenlyCategory
