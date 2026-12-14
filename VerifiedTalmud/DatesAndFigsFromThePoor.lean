import VerifiedTalmud.Catalog
/-! 5:5:1. The first flag marks dates or dried figs, the second a large gift. Slices and pieces of fig cake are tithed one by one whatever the size of the gift. Rebbi Jehudah limits mixing to a large gift; a small gift is tithed piece by piece. Rebbi Jehudah is the Tanna of the Mishnah. -/
namespace Talmud.DatesAndFigsFromThePoor
open Catalog

def words : List String := ["משנה:", "הַלּוֹקֵחַ", "מִן", "הֶעָנִי", "וְכֵן", "הֶעָנִי", "שֶנִּיתְּנוּ", "לוֹ", "פְרוּסוֹת", "אוֹ", "פִילְחֵי", "דְּבֵילָה", "מְעַשֵּׂר", "מִכָּל", "אֶחָד", "וְאֶחָד.", "בִּתְמָרִים", "וּבִגְרוֹגְרוֹת", "בּוֹלֵל", "וְנוֹטֵל.", "אָמַר", "רִבִּי", "יְהוּדָה", "אֵימָתַי", "בִּזְמַן", "שֶׁמַּתָּנָה", "מְרוּבָּה.", "אֲבָל", "בִּזְמַן", "שֶׁמַּתָּנָה", "מְמוּעֶטֶת", "מְעַשֵּׂר", "מִכָּל", "אֶחָד", "וְאֶחָד.", "הַלּוֹקֵחַ", "מִן", "הַסִּיטוֹן", "וְחָזַר", "וְלָקַח", "מִמֶּנּוּ", "שְׁנִיָיה", "לֹא", "יְעַשֵּׂר", "מִזֶּה", "עַל", "זֶה", "אֲפִילוּ", "מֵאוֹתוֹ", "הַסּוּג", "אֲפִילוּ", "מֵאוֹתוֹ", "הַמִּין.", "נֶאֱמָן", "הַסִּיטוֹן", "לוֹמַר", "מִשֶּׁל", "אֶחָד", "הֵן."]

abbrev mayMix (driedFruit largeGift : Bool) := driedFruit && largeGift

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 4 = ["אָמַר", "רִבִּי", "יְהוּדָה", "אֵימָתַי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 5 = ["פְרוּסוֹת", "אוֹ", "פִילְחֵי", "דְּבֵילָה", "מְעַשֵּׂר"]) ∧
    (mayMix false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 6 = ["אָמַר", "רִבִּי", "יְהוּדָה", "אֵימָתַי", "בִּזְמַן", "שֶׁמַּתָּנָה"]) ∧
    (mayMix true true = true ∧ mayMix true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DatesAndFigsFromThePoor
