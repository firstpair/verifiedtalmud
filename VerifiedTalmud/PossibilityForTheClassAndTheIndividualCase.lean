import VerifiedTalmud.Catalog
/-! 19:1:11. Use two possible instances to illustrate the reply about an altar. A class admits advance preparation when at least one instance does. The repeated word for kind motivates the comparison. This models the logical reply without deciding the opening practical question. -/
namespace Talmud.PossibilityForTheClassAndTheIndividualCase
open Catalog

def words : List String := ["גַּבֵּי", "תִינּוֹק", "מַה", "אִית", "לָךְ.", "שֶׁמָּא", "יְחֶלֶה", "תִינּוֹק", "וְנִמְצָא", "דוֹחֶה", "שַׁבָּת", "בְּלֹא", "מִילָה.", "הָתִיבוּן.", "הֲרֵי", "מִזְבֵּחַ", "שֶׁנָּפַל", "בַּשַׁבָּת", "הֲרֵי", "אֵינוֹ", "רָאוּי", "לִיבָּנוֹת", "בַּשַׁבָּת.", "מִין", "מִזְבֵּחַ", "רָאוּי", "לִיבָּנוֹת", "מֵאֶתְמוֹל.", "הַגַּע", "עַצְמָךְ", "שֶׁנּוֹלְדָה", "לוֹ", "יַבּוֹלֶת.", "הֲרֵי", "אֵינוֹ", "רָאוּי", "לְחוֹתְכָהּ", "בַּשַׁבָּת.", "מִין", "יַבּוֹלֶת", "רְאוּיָה", "לִיחָתֵךְ", "מֵאֶתְמוֹל.", "הַגַּע", "עַצְמָךְ", "שֶׁחָל", "אַרָבָּעָה", "עָשָׂר", "לִהְיוֹת", "בַּשַׁבָּת.", "הֲרֵי", "אֵינוֹ", "רָאוּי", "לְהַזּוֹת", "בַּשַׁבָּת.", "מִין", "הַזָּיָיה", "רְאוּיָה", "לְהַזּוֹת", "מֵאֶתְמוֹל."]

abbrev typical1189 (first second : Bool) := first || second

theorem textualCase (b : Bool) :
    ((words.drop 14).take 14 = ["הֲרֵי", "מִזְבֵּחַ", "שֶׁנָּפַל", "בַּשַׁבָּת", "הֲרֵי", "אֵינוֹ", "רָאוּי", "לִיבָּנוֹת", "בַּשַׁבָּת.", "מִין", "מִזְבֵּחַ", "רָאוּי", "לִיבָּנוֹת", "מֵאֶתְמוֹל."]) ∧
    (typical1189 false b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 38).take 5 = ["מִין", "יַבּוֹלֶת", "רְאוּיָה", "לִיחָתֵךְ", "מֵאֶתְמוֹל."] ∧
     (words.drop 55).take 5 = ["מִין", "הַזָּיָיה", "רְאוּיָה", "לְהַזּוֹת", "מֵאֶתְמוֹל."]) ∧
    (typical1189 a b ≠ (a && b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PossibilityForTheClassAndTheIndividualCase
