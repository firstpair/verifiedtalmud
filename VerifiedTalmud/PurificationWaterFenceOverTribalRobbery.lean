import VerifiedTalmud.Catalog
/-! 1:5:1–2. The first flag marks heave given for olives being crushed, the second that it was given. It is heave, but he must give again. The first flag marks the fence for the purification water, the second robbery of the priestly tribe. The baraita still requires a second heave, so the fence prevails. Rebbi Hila is the catalog’s rabbi-ila-jerusalem, which lists this spelling. -/
namespace Talmud.PurificationWaterFenceOverTribalRobbery
open Catalog

def paragraph1 : List String := ["משנה:", "אֵין", "תּוֹרְמִין", "שֶׁמֶן", "עַל", "זֵיתִים", "הַנִּכְתָּשִׁין", "וְלֹא", "יַיִן", "עַל", "עֲנָבִים", "הַנִּדְרָכוֹת.", "וְאִם", "תָּרַם", "תְּרוּמָה", "יַחְזוֹר", "וְיִתְרוֹם.", "הָרִאשׁוֹנָה", "מְדַמָּעַת", "בִּפְנֵי", "עַצְמָהּ", "וְחַיָיבִין", "עָלֶיהָ", "חוֹמֶשׁ", "אֲבָל", "לֹא", "שְׁנִיָיה.", "וְתוֹרְמִין", "שֶׁמֶן", "עַל", "זֵיתִים", "הַנִּכְבָּשִׁין", "וְיַיִן", "עַל", "עֲנָבִים", "לַעֲשוֹתָן", "צִימּוּקִין.", "מִי", "שֶׁתָּרַם", "שֶׁמֶן", "עַל", "זֵתִים", "לַאֲכִילָה", "וְזֵתִים", "עַל", "זֵתִים", "לַאֲכִילָה", "וְיַיִן", "עַל", "עֲנָבִים", "לַאֲכִילָה", "וַעֲנָבִים", "עַל", "עֲנָבִים", "לַאֲכִילָה", "וְנִמְלַךְ", "לְדוֹרְכָן", "אֵינוֹ", "צָרִיךְ", "לִתְרוֹם.", "אֵין", "תּוֹרְמִין", "מִדָּבָר", "שֶׁנִּגְמְרָה", "מְלַאכְתּוֹ", "עַל", "דָּבָר", "שֶׁלֹּא", "נִגְמְרָה", "מְלַאכְתּוֹ", "וְלֹא", "מִדָּבָר", "שֶׁלֹּא", "נִגְמְרָה", "מְלַאכְתּוֹ", "עַל", "דָּבָר", "שֶׁנִּגְמְרָה", "מְלַאכְתּוֹ", "וְלֹא", "מִדָּבָר", "שֶׁלֹּא", "נִגְמְרָה", "מְלַאכְתּוֹ", "עַל", "דָּבָר", "שֶׁלֹּא", "נִגְמְרָה", "מְלַאכְתּוֹ", "וְאִם", "תָּרְמוּ", "תְּרוּמָתָן", "תְרוּמָה."]
def paragraph2 : List String := ["הלכה:", "תַּמָּן", "תַּנִּינָן", "אֵין", "תּוֹרְמִין", "מִדָּבָר", "שֶׁנִּגְמְרָה", "מְלַאכְתּוֹ", "עַל", "דָּבָר", "שֶׁלֹּא", "נִגְמְרָה", "מְלַאכְתּוֹ", "וְהָכָא", "אַתְּ", "אָמַר", "הָכֵן.", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "מִפְּנֵי", "גֶּדֶר", "מֵי", "חַטָּאת", "שֶׁלֹּא", "יְהוּ", "מֵי", "חַטָּאת", "בְּטֵילִין.", "מִי", "חָמוּר", "גֶּזֶל", "הַשֵּׁבֶט", "אוֹ", "גֶדֶר", "מֵי", "חַטָּאת.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא", "זֵיתִין", "עַל", "הַזֵּיתִין", "וְהוּא", "עָתִיד", "לְכוֹתְשָׁן", "עֲנָבִים", "עַל", "עֲנָבִים", "וְהוּא", "עָתִיד", "לְדוֹרְכָן", "תְּרוּמָה", "וְיַחְזוֹר", "וְיִתְרוֹם.", "הֲרֵי", "יֵשׁ", "כָּאן", "גֶּזֶל", "הַשֵּׁבֶט", "וְגֶדֶר", "מֵי", "חַטָּאת.", "וְתַנֵּי", "עֲלָהּ", "תְּרוּמָה", "וְיִתְרוֹם.", "הָדָא", "אָמְרָה", "שֶׁגֶּדֶר", "מֵי", "חַטָּאת", "חָמוּר", "מִגֶּזֶל", "הַשֵּׁבֶט."]

def words : List String := paragraph1 ++ paragraph2
abbrev separateAgain (onCrushedOlives alreadyGave : Bool) := onCrushedOlives && alreadyGave
abbrev heaveAgain (fence robbery : Bool) := fence || (fence && robbery)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 110).take 5 = ["רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 112).take 4 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן", "מִפְּנֵי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 5 = ["וְאִם", "תָּרַם", "תְּרוּמָה", "יַחְזוֹר", "וְיִתְרוֹם."]) ∧
    (separateAgain true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 162).take 8 = ["הָדָא", "אָמְרָה", "שֶׁגֶּדֶר", "מֵי", "חַטָּאת", "חָמוּר", "מִגֶּזֶל", "הַשֵּׁבֶט."]) ∧
    (heaveAgain true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PurificationWaterFenceOverTribalRobbery
