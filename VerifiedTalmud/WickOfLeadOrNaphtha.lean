import VerifiedTalmud.Catalog
/-! 7:2:2–3. A true flag selects the description in which it descends and burns the innards. A false flag selects lighting it and casting it into the mouth. On the second description the Mishnah is read as a wick of naphtha. -/
namespace Talmud.WickOfLeadOrNaphtha
open Catalog

def paragraph2 : List String := ["הלכה:", "מִצְוַת", "הַנִּשְׂרָפִין", "כול׳.", "וְיִתֵּן", "קָשָׁה", "בִּפְנֵי", "עַצְמוֹ.", "אָמַר.", "שֶׁלֹּא", "יָמוּת.", "שֶׁכֵּן", "מָצִינוּ", "שֶׁבְּשָׁעָה", "שֶׁסׇּתַם", "חִזְקִיָּהוּ", "אֶת", "מוֹצָא", "מֵימֵי", "גִיחוֹן", "הָעֶלְיוֹן", "בְּמָנִים", "דַּקִּים", "סְתָמָן."]
def paragraph3 : List String := ["רִבִּי", "קְרִיסְפָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "בִּפְתִילָה", "שֶׁלְּבַעַץ", "הִיא", "מַתְנִיתָא.", "מָהוּ", "בִּפְתִילָה", "שֶׁלְּבַעַץ.", "רָבָּנִין", "דְּקַיְסָרִין", "אָמְרִין.", "אֵבֵר", "וְקַסִּטֵיטרִיּוֹן", "מְעוּרָבִין.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "אַתְיָא", "כְמָאן", "דָּמַר.", "מַדְלִיק", "אֶת", "הַפְּתִילָה", "וְזוֹרְקָהּ", "לְתוֹךְ", "פִּיו.", "בְּרַם", "כְּמָאן", "דָּמַר.", "יוֹרֶדֶת", "לְתוֹךְ", "מֵיעָיו", "וְחוֹמֶרֶת", "אֶת", "בְּנֵי", "מֵיעָיו.", "בִּפְתִילָה", "שֶׁלְּנֶפְט", "הִיא", "מַתְנִיתָא."]

def words : List String := paragraph2 ++ paragraph3
abbrev leadFits (burnsInside : Bool) := !burnsInside

def inPassage (p : Person) : Bool :=
  if p = «hezekiah» then decide ((words.drop 15).take 1 = ["חִזְקִיָּהוּ"]) else
  if p = «rebbi-crispus» then decide ((words.drop 25).take 1 = ["קְרִיסְפָּא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 1 = ["יוֹחָנָן."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 44).take 3 = ["יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «hezekiah» = true ∧
     inPassage «rebbi-crispus» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 50).take 6 = ["מַדְלִיק", "אֶת", "הַפְּתִילָה", "וְזוֹרְקָהּ", "לְתוֹךְ", "פִּיו."] ∧
     (words.drop 59).take 7 = ["יוֹרֶדֶת", "לְתוֹךְ", "מֵיעָיו", "וְחוֹמֶרֶת", "אֶת", "בְּנֵי", "מֵיעָיו."]) ∧
    (leadFits b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «hezekiah» = true ∧
     inPassage «rebbi-crispus» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 9).take 2 = ["שֶׁלֹּא", "יָמוּת."]) ∧
    (leadFits a = leadFits b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WickOfLeadOrNaphtha
