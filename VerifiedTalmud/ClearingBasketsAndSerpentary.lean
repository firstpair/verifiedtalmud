import VerifiedTalmud.Catalog
/-! 18:1:1. The first flag says the clearing is for guests or the House of Study; the second that the baskets form a storehouse. Clearing is allowed for those needs, but not from a storehouse. The first flag says Rabban Simeon ben Gamliel’s view is followed; the second that the item is serpentary. The anonymous mishna forbids it, and he permits it because it feeds ravens. -/
namespace Talmud.ClearingBasketsAndSerpentary
open Catalog

def words : List String := ["משנה:", "מְפַנִּין", "אֲפִילוּ", "אַרְבַּע", "וְחָמֵשׁ", "קוּפּוֹת", "שֶׁל", "תֶּבֶן", "וְשֶׁל", "תְּבוּאָה", "מִפְּנֵי", "הָאוֹרְחִין", "וּמִפְּנֵי", "בִיטּוּל", "בֵּית", "הַמִּדְרָשׁ.", "אֲבָל", "לֹא", "אֶת", "הָאוֹצָר.", "מְפַנִּין", "תְּרוּמָה", "טְהוֹרָה", "וּדְמַאי", "וּמַעֲשֵׂר", "רִאשׁוֹן", "שֶׁנִּיטְּלָה", "תְרוּמָתוֹ", "וּמַעֲשֵׂר", "שֵׁנִי", "וְהֶקְדֵּשׁ", "שֶׁנִּפְדּוּ", "וְהַתּוּרְמוֹס", "הַיָּבֵשׁ", "מִפְּנֵי", "שֶׁהוּא", "מַאֲכָל", "לָעֲנִיִּים.", "אֲבָל", "לֹא", "אֶת", "הַטֵּבֵל", "וְלֹא", "אֶת", "מַעֲשֵׂר", "רִאשׁוֹן", "שֶׁלֹּא", "נִיטְּלָה", "תְרוּמָתוֹ", "וְלֹא", "אֶת", "מַעֲשֵׂר", "שֵׁנִי", "וְהֶקְדֵּשׁ", "שֶׁלֹּא", "נִפְדּוּ.", "לֹא", "אֶת", "הַלּוּף", "וְלֹא", "אֶת", "הַחַרְדָּל.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "מַתִּיר", "בַּלּוּף", "מִפְּנֵי", "שֶׁהוּא", "מַאֲכַל", "לָעוֹרְבִים:"]

abbrev mayClear (forGuests isStorehouse : Bool) : Bool := forGuests && !isStorehouse
abbrev serpentaryMovable (followsRabbanSimeon isSerpentary : Bool) : Bool := !isSerpentary || followsRabbanSimeon

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 62).take 5 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "מַתִּיר"]) else
  false

theorem textualCase (g s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 10).take 10 = ["מִפְּנֵי", "הָאוֹרְחִין", "וּמִפְּנֵי", "בִיטּוּל", "בֵּית", "הַמִּדְרָשׁ.", "אֲבָל", "לֹא", "אֶת", "הָאוֹצָר."]) ∧
    (mayClear g s = true ↔ g = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 62).take 10 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "מַתִּיר", "בַּלּוּף", "מִפְּנֵי", "שֶׁהוּא", "מַאֲכַל", "לָעוֹרְבִים:"]) ∧
    (serpentaryMovable r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ClearingBasketsAndSerpentary
