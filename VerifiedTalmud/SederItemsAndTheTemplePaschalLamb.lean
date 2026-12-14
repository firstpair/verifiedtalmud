import VerifiedTalmud.Catalog
/-! 10:3:1. Mazzah, Romaine lettuce and ḥaroset are three; with the two cooked dishes they are five. The mishnah adds that ḥaroset is not an obligation, and Rebbi Eleazar ben Rebbi Sadoq says it is; the catalog has two entries for that name, so no person is linked. In the Temple the body of the Paschal lamb itself is brought as well, one more item. -/
namespace Talmud.SederItemsAndTheTemplePaschalLamb
open Catalog

def words : List String := ["משנה:", "הֵבִיאוּ", "לְפָנָיו", "יְרָקוֹת", "וַחֲזֶרֶת", "מְטַבֵּל", "בַּחֲזֶרֶת", "עַד", "שֶׁהוּא", "מַגִּיעַ", "לְפַרְפֶּרֶת", "הַפַּת.", "הֵבִיאוּ", "לְפָנָיו", "מַצָּה", "וַחֲזֶרֶת", "וַחֲרוֹסֶת", "וּשְׁנֵי", "תַבְשִׁילִין", "אַף", "עַל", "פִּי", "שֶׁאֵין", "חֲרוֹסֶת", "מִצְוָה.", "רִבִּי", "לִעֶזֶר", "בֵּי", "רִבִּי", "צָדוֹק", "אוֹמֵר", "מִצְוָה.", "וּבַמִּקְדָּשׁ", "מְבִיאִין", "לְפָנָיו", "גּוּפוֹ", "שֶׁל", "פֶּסַח:"]

abbrev servedItems (inTemple : Bool) (cooked : Nat) : Nat := 3 + cooked + (if inTemple then 1 else 0)

theorem textualCase  :
    ((words.drop 12).take 7 = ["הֵבִיאוּ", "לְפָנָיו", "מַצָּה", "וַחֲזֶרֶת", "וַחֲרוֹסֶת", "וּשְׁנֵי", "תַבְשִׁילִין"]) ∧
    (servedItems false 2 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 5 = ["וּבַמִּקְדָּשׁ", "מְבִיאִין", "לְפָנָיו", "גּוּפוֹ", "שֶׁל"]) ∧
    (servedItems true 2 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SederItemsAndTheTemplePaschalLamb
