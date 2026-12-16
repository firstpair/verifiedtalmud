import VerifiedTalmud.Catalog
/-! 2:5:4. True denotes the later year. The proposal assigns each crop to the year of its sustaining water. Equal water years force equal assignments. Seed and vegetable uses receive opposite years. The objection challenges an explanation that holds the sustaining water fixed. -/
namespace Talmud.TheEgyptianBeanObjection
open Catalog

def words : List String := ["מְנַיִין", "שֶׁהִילְּכוּ", "בְיֶרֶק", "בִּשְׁעַת", "לְקִיטָתוֹ", "עִישּׂוּרוֹ.", "מִגָּרְנְךָ", "וּמִיִּקְבֶךָ", "מַה", "גוֹרֶן", "וְיֶקֶב", "שֶׁהֵן", "חַיִין", "מִמֵּי", "הַשָּׁנָה", "שֶׁעָבְרָה", "אַתְּ", "מְהַלֵּךְ", "בָּהֶן", "לְשֶׁעָבָר.", "וְאֵילּוּ", "הוֹאִיל", "וְהֵן", "חַיִין", "מִמֵּי", "הַשָּׁנָה", "הַבָּאָה", "אַתְּ", "מְהַלֵּךְ", "בָּהֶן", "לָבֹא.", "הָתִיבוֹן", "הֲרֵי", "פוּל", "הַמִּצְרִי", "זְרָעוֹ", "לְזֶרַע", "מִתְעַשֵּׂר", "לְשֶׁעָבָר", "זְרָעוֹ", "לְיֶרֶק", "מִתְעַשֵּׂר", "לָבֹא.", "וּקְסָמָהּ", "בְּיָדֵיהּ", "זְרָעוֹ", "לְזֶרַע", "הוּא", "חָיָה", "מִמֵּי", "הַשָּׁנָה", "שֶׁעָבְרָה", "זְרָעוֹ", "לְיֶרֶק", "הוּא", "חָיָיה", "מִמֵּי", "הַשָּׁנָה", "הַבָּאָה."]

abbrev water428 (later : Bool) := later
abbrev bean428 (vegetable : Bool) := vegetable

theorem textualCase (a b : Bool) :
    ((words.drop 6).take 2 = ["מִגָּרְנְךָ", "וּמִיִּקְבֶךָ"] ∧
     (words.drop 20).take 11 = ["וְאֵילּוּ", "הוֹאִיל", "וְהֵן", "חַיִין", "מִמֵּי", "הַשָּׁנָה", "הַבָּאָה", "אַתְּ", "מְהַלֵּךְ", "בָּהֶן", "לָבֹא."]) ∧
    (a = b → water428 a = water428 b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (y : Bool) :
    ((words.drop 35).take 8 = ["זְרָעוֹ", "לְזֶרַע", "מִתְעַשֵּׂר", "לְשֶׁעָבָר", "זְרָעוֹ", "לְיֶרֶק", "מִתְעַשֵּׂר", "לָבֹא."]) ∧
    (¬ (water428 y = bean428 false ∧ water428 y = bean428 true)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.TheEgyptianBeanObjection
