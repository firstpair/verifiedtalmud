import VerifiedTalmud.Catalog
/-! 6:3:7. The flag says whether it could be done the day before. It could be cut the day before. -/
namespace Talmud.AltarFellOnShabbat
open Catalog

def words : List String := ["גַּבֵּי", "[תִינּוֹק]", "מַה", "אִית", "לָךְ.", "שֶׁמָּא", "יְחֶלֶה", "הַתִּינּוֹק", "וְנִמְצָא", "דוֹחֶה", "אֶת", "הַשַּׁבָּת", "בְּלֹא", "מִילָה.", "הָתִיבוּן.", "הֲרֵי", "מִזְבֵּחַ", "שֶׁנָּפַל", "בַּשַׁבָּת.", "הֲרֵי", "אֵינוֹ", "רָאוּי", "לִיבָּנוֹת", "מֵאֶתְמוֹל.", "הַגַּע", "עַצְמָךְ", "שֶׁנּוֹלְדָה", "לוֹ", "יַבּוֹלֶת.", "הֲרֵי", "אֵינוֹ", "רָאוּי", "לְחוֹתְכָהּ", "בַּשַׁבָּת.", "מִין", "יַבּוֹלֶת", "רְאוּיָה", "לִיחָתֵךְ", "מֵאֶתְמוֹל.", "הַגַּע", "עַצְמָךְ", "שֶׁחָל", "יוֹם", "הַשְּׁבִיעִי", "שֶׁלּוֹ", "לִהְיוֹת", "בַּשַׁבָּת.", "הֲרֵי", "אֵינוֹ", "רָאוּי", "לְהַזּוֹת", "בַּשַׁבָּת.", "מִן", "הַזָּיָיה", "רְאוּיָה", "לִהְיוֹת", "מֵאֶתְמוֹל."]

abbrev preparable3142 (beforeShabbat : Bool) : Bool := beforeShabbat

theorem textualCase  :
    ((words.drop 14).take 5 = ["הָתִיבוּן.", "הֲרֵי", "מִזְבֵּחַ", "שֶׁנָּפַל", "בַּשַׁבָּת."]) ∧
    (preparable3142 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 5 = ["מִין", "יַבּוֹלֶת", "רְאוּיָה", "לִיחָתֵךְ", "מֵאֶתְמוֹל."]) ∧
    (preparable3142 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AltarFellOnShabbat
