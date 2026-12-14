import VerifiedTalmud.Catalog
/-! 2:1:20. The flag marks a dish that improves as it cooks down. The first list has three kinds and he adds two. -/
namespace Talmud.DishThatImproves
open Catalog

def words : List String := ["חָזְרוּ", "לוֹמַר", "תַּבְשִׁיל", "שֶׁהוּא", "מִצְטַמֵּק", "וְיָפֶה", "לוֹ", "אָסוּר", "מִצְטַמֵּק", "וְרַע", "לוֹ", "מוּתָּר.", "אֵי", "זֶהוּ", "תַּבְשִׁיל", "שֶׁהוּא", "מִצְטַמֵּק", "וְיָפֶה", "לוֹ", "כְּרוּב", "וַאֲפוּנִין", "וּבָשֶָׂר", "טָרוּף.", "אָמַר", "רִבִּי", "תַּנְחוּם", "בַּר", "עִילַאי", "אַף", "רָאשֵׁי", "לִפְתּוֹת", "וְרָאשֵׁי", "קֵפַלּוֹטוֹת", "עָשׂוּ", "אוֹתָן", "כְּתַבְשִׁיל", "שֶׁהוּא", "מִצְטַמֵּק", "וְיָפֶה", "לוֹ.", "בֵּצִים", "מָה", "הֵן.", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "יִשְׁמָעֵאל.", "רִבִּי", "יִרְמְיָה", "רִבִּי", "חֲנִינָה", "בְשֵׁם", "רִבִּי", "יִשְׁמָעֵאל", "בֵּי", "רִבִּי", "יוֹסֵי", "אַבָּא", "עָלָה", "לְבֵיתוֹ", "וּמָצָא", "שָׁם", "בֵּצִים", "וְאָסַר", "חַמִּין", "וְהִתִּיר.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נָתָן", "בְּשֵׁם", "רִבִּי", "חָמָא", "בַּר", "חֲנִינָה", "אֲנִי", "וְאַבָּא", "עָלִינוּ", "לְחַמַּת", "גָּדֵר", "וְהֵבִיאוּ", "לְפָנֵינוּ", "בֵּצִים", "קְטָנוֹת", "כְּחִזְרִרִין", "וְטַעֲמוֹן", "יָפֶה", "כְּפִינְקְרֵסִין."]

abbrev forbidden (improves : Bool) := improves

def inPassage (p : Person) : Bool :=
  if p = «rebbi-tanhum-b-ilai» then decide ((words.drop 25).take 3 = ["תַּנְחוּם", "בַּר", "עִילַאי"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 54).take 4 = ["יִשְׁמָעֵאל", "בֵּי", "רִבִּי", "יוֹסֵי"]) else
  if p = «rebbi-samuel-b-natan» then decide ((words.drop 68).take 3 = ["שְׁמוּאֵל", "בַּר", "נָתָן"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 73).take 3 = ["חָמָא", "בַּר", "חֲנִינָה"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 49).take 1 = ["יִרְמְיָה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rebbi-tanhum-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rebbi-samuel-b-natan» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 2).take 10 = ["תַּבְשִׁיל", "שֶׁהוּא", "מִצְטַמֵּק", "וְיָפֶה", "לוֹ", "אָסוּר", "מִצְטַמֵּק", "וְרַע", "לוֹ", "מוּתָּר."]) ∧
    (forbidden i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rebbi-tanhum-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rebbi-samuel-b-natan» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 19).take 4 = ["כְּרוּב", "וַאֲפוּנִין", "וּבָשֶָׂר", "טָרוּף."] ∧
     (words.drop 28).take 5 = ["אַף", "רָאשֵׁי", "לִפְתּוֹת", "וְרָאשֵׁי", "קֵפַלּוֹטוֹת"]) ∧
    (a = 3 → b = 2 → a + b = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DishThatImproves
