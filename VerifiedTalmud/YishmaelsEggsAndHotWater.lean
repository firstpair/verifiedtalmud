import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:1:11. If reduction either helps or harms and this is the deciding test, the rulings in Rabbi Yishmael’s account force opposite classifications for hot water and eggs. A shared test based on beneficial reduction yields different decisions precisely when the foods differ in that respect. -/
namespace Talmud.YishmaelsEggsAndHotWater
open Catalog

def words : List String := ["חָזְרוּ", "לוֹמַר.", "תַּבְשִׁיל", "שֶׁהוּא", "מִצְטַמֵּק", "וְיָפֶה", "לוֹ", "אָסוּר.", "תַּבְשִׁיל", "שֶׁהוּא", "מִצְטַמֵּק", "וְרַע", "לוֹ", "מוּתָּר.", "אֵי", "זֶהוּ", "תַּבְשִׁיל", "שֶׁהוּא", "מִצְטַמֵּק", "וְיָפֶה", "לוֹ.", "כְּגוֹן", "אַכְּרוּב", "וַאֲפוּנִים", "וּבָשָׂר", "טָרוּף.", "אָמַר", "רִבִּי", "תַּנְחוּם", "בַּר", "עִילַּאי.", "אַף", "רָאשֵׁי", "לִפְתּוֹת", "וְרָאשֵׁי", "קֱפַלוֹטוֹת", "עָשׂוּ", "אוֹתָן", "כְּתַבְשִׁיל", "שֶׁהוּא", "מִצְטַמֵּק", "וְיָפֶה", "לוֹ.", "בֵּצִים", "מַה", "הֵן.", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי.", "אַבָּא", "עָלָה", "לְבֵיתוֹ", "וּמָצָא", "שָׁם", "חַמִּין", "וְהִתִּיר.", "בֵּצִים", "וְאָסַר.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נָתָן", "בְּשֵׁם", "רִבִּי", "חָמָא", "בַר", "חֲנִינָה.", "אֲנִי", "וְאַבָּא", "עָלִינוּ", "לְחַמַּת", "גָּדֵר", "וְהֵבִיאוּ", "לְפָנֵינוּ", "בֵצִים", "קְטַנִּים", "כְּחוּזַרָרִין", "וְטַעֲמָן", "יָפֶה", "כְפִנְקְרֵיסִין."]

def allowed (improves : Bool) := !improves

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 49).take 4 = ["רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rebbi-tanhum-b-ilai» then decide ((words.drop 27).take 4 = ["רִבִּי", "תַּנְחוּם", "בַּר", "עִילַּאי."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 46).take 3 = ["רִבִּי", "יוֹסֵי", "בְשֵׁם"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 53).take 2 = ["אַבָּא", "עָלָה"]) else
  if p = «rebbi-samuel-b-natan» then decide ((words.drop 62).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "נָתָן"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 67).take 4 = ["רִבִּי", "חָמָא", "בַר", "חֲנִינָה."]) else
  false

theorem textualCase (water eggs : Bool) :
    (participant «rebbi-tanhum-b-ilai» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rebbi-samuel-b-natan» = true ∧
     participant «rabbi-hama-b-r-hanina» = true) ∧
    ((inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 2).take 12 = ["תַּבְשִׁיל", "שֶׁהוּא", "מִצְטַמֵּק", "וְיָפֶה", "לוֹ", "אָסוּר.", "תַּבְשִׁיל", "שֶׁהוּא", "מִצְטַמֵּק", "וְרַע", "לוֹ", "מוּתָּר."] ∧
     (words.drop 58).take 4 = ["חַמִּין", "וְהִתִּיר.", "בֵּצִים", "וְאָסַר."]) ∧
    ((allowed water = true ∧ allowed eggs = false) ↔ water = false ∧ eggs = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases water <;> cases eggs <;> decide

theorem consequence (x y : Bool) :
    (participant «rebbi-tanhum-b-ilai» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rebbi-samuel-b-natan» = true ∧
     participant «rabbi-hama-b-r-hanina» = true) ∧
    ((inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 43).take 3 = ["בֵּצִים", "מַה", "הֵן."] ∧
     (words.drop 60).take 2 = ["בֵּצִים", "וְאָסַר."]) ∧
    (allowed x ≠ allowed y ↔ x ≠ y)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.YishmaelsEggsAndHotWater
