import VerifiedTalmud.Catalog
/-! 2:1:7–8. Count silver and gold. A true flag marks a sin or guilt offering. The exception of the leper is discussed afterwards. -/
namespace Talmud.SinOfferingNoLibations
open Catalog

def paragraph7 : List String := ["וְהָתַנֵּי.", "סֵדֶר", "מְנָחוֹת", "כָּךְ", "הִיא.", "מְבִיאִין", "מִתּוֹךְ", "בֵּיתוֹ", "בִּכְלִי", "כֶסֶף", "וּבִכְלִי", "זָהָב.", "וּרְאוּיָה", "לִיקָּרֵב", "בִּכְלִי", "שָׁרֵת."]
def paragraph8 : List String := ["תַּנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "מִפְּנֵי", "מַה", "אָמְרוּ.", "כָּל", "הַחַטָּאוֹת", "וְהָאֲשָׁמוֹת", "שֶׁבַּתּוֹרָה", "אֵין", "טְעוּנִין", "נְסָכִים.", "שֶׁלֹּא", "יְהֵא", "קָרְבָּנוֹ", "שֶׁלַּחוֹטֵא", "נִרְאֶה", "מְהוּדָּר", ".", "הָתִיבוּן.", "הֲרֵי", "חַטָּאתוֹ", "וָאֲשָׁמוֹ", "שֶׁלַּמְצוֹרָע.", "אִין", "תֵּימַר", "שֶׁאֵינוֹ", "חוֹטֵא.", "הָאָמַר", "רִבִּי", "יִצְחָק.", "זֹאת", "תִּהְיֶה", "תּוֹרַת", "הַמְצוֹרָע.", "זֹאת", "תּוֹרַת", "הַמּוֹצִיא", "שֵׁם", "רַע.", "אָמַר", "רִבִּי", "לָא.", "מִכֵּיוָן", "שֶׁנִּתְיַיסֵּר", "וּכְתִיב", "וְנִקְלָה", "אָחִיךָ", "לְעִינֶיךָ", "כְמִי", "שֶׁאֵינוֹ", "חוֹטֵא."]

def words : List String := paragraph7 ++ paragraph8
abbrev libations (sinOffering : Bool) := !sinOffering

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 3 = ["שִׁמְעוֹן", "בֶּן", "יוֹחַי."]) else
  false

theorem textualCase (s g : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 4 = ["בִּכְלִי", "כֶסֶף", "וּבִכְלִי", "זָהָב."]) ∧
    (s = 1 → g = 1 → s + g = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 7 = ["כָּל", "הַחַטָּאוֹת", "וְהָאֲשָׁמוֹת", "שֶׁבַּתּוֹרָה", "אֵין", "טְעוּנִין", "נְסָכִים."]) ∧
    (libations s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SinOfferingNoLibations
