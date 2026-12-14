import VerifiedTalmud.Catalog
/-! 1:3:17–18. A true flag marks the ruling that looks to the produce being on the body, a false flag the one that looks to the moment of placing it. A true flag marks lees that have dried. -/
namespace Talmud.EyeSalveNullified
open Catalog

def paragraph17 : List String := ["יַיִן", "לְקִילוֹר", "קֶמַח", "לַעֲשׂוֹתוֹ", "מָלוּגְמָא", "חַיָיבִין", "בְּוַדַּאי", "וְאֵין", "צוֹרֶךְ", "לוֹמַר", "בִּדְמַאי", "הֵן", "עַצְמָן", "פְּטוּרִין", "מִן", "הַוַּדַּאי.", "הָכָא", "אַתְּ", "אֲמַר", "פְּטוּרִין", "מִן", "הַוַּדַּאי", "וְהָכָא", "אַתְּ", "אֲמַר", "פְּטוּרִין", "מִן", "הַדְּמַאי.", "כַּאן", "עַל", "גַּב", "גּוּפוֹ", "הוּא", "בָטֵל", "וְכַאן", "כֵּיוָן", "שֶׁהוּא", "נוֹתְנוֹ", "הוּא", "בָטֵל."]
def paragraph18 : List String := ["וְהָתַנִּי", "קִילוֹר", "שֶׁל", "עֲבוֹדָה", "זָרָה", "אָסוּר", "בַּהֲנָיָיה.", "שַׁנְיָיא", "הִיא", "דִּכְתִיב", "לֹא", "יִדְבַּק", "בְּיָדְךָ", "מְאוּמָה", "מִן", "הַחֶרֶם.", "מַה", "בֵּינָן", "לִשְׁמָרִים", "שֵׁל", "גּוֹי", "אִילּוּ", "שְׁמָרִים", "שֵׁל", "גּוֹי", "שֶׁמָּא", "אֵינָן", "אֲסוּרִין", "בַּהֲנָיָיה.", "הָא", "שְׁמָרִים", "שֶׁיָּבְשׁוּ", "אֵין", "בָּהֶן", "מִשּׁוּם", "הֲנָיָית", "עֲבוֹדָה", "זָרָה."]

def words : List String := paragraph17 ++ paragraph18
abbrev nullifiedOnBody (applied : Bool) := applied
abbrev benefitBan (dried : Bool) := !dried

theorem textualCase (a b : Bool) :
    ((words.drop 28).take 12 = ["כַּאן", "עַל", "גַּב", "גּוּפוֹ", "הוּא", "בָטֵל", "וְכַאן", "כֵּיוָן", "שֶׁהוּא", "נוֹתְנוֹ", "הוּא", "בָטֵל."]) ∧
    (nullifiedOnBody a ≠ nullifiedOnBody b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (d : Bool) :
    ((words.drop 69).take 9 = ["הָא", "שְׁמָרִים", "שֶׁיָּבְשׁוּ", "אֵין", "בָּהֶן", "מִשּׁוּם", "הֲנָיָית", "עֲבוֹדָה", "זָרָה."]) ∧
    (benefitBan d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.EyeSalveNullified
