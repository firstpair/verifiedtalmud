import VerifiedTalmud.Catalog
/-! 7:8:8. The flag marks the time when blasphemers had multiplied. The story repeats the pair twice, one rending for each blasphemy. -/
namespace Talmud.RendingNowadays
open Catalog

def words : List String := ["מָהוּ", "לִקְרוֹעַ", "בִּזְמַן", "הַזֶּה.", "רִבִּי", "יוֹסֵה", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "חִיָיה", "בַּר", "בָּא", "רִבִּי", "חִזְקִיָּה", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מִשֶׁרָבוּ", "הַגּוֹדְפַנִּים", "פָּסְקוּ", "מִלִּקְרוֹעַ.", "מָהוּ", "לִקְרוֹעַ", "עַל", "הַכִּינּוּיִין", "בִּזְמַן", "הַזֶּה.", "נִישְׁמְעִינָהּ", "מֵהָדָא.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "הֲוָה", "מְהַלֵּךְ", "בְּאִיסְרָטָא.", "פָּגַע", "בֵּיהּ", "חַד", "כּוּתַיי", "וַהֲוָה", "מְגַדֵּף", "וְהוּא", "קָרַע", "מְגַדֵּף", "וְהוּא", "קָרַע.", "נְחַת", "לֵיהּ", "מִן", "חַמְרָא", "וִיהַב", "לֵיהּ", "מַרְתּוּקָא", "גַו", "לִיבֵּיהּ.", "אֲמַר", "לֵיהּ.", "בַּר", "כּוּתַיי.", "אִית", "לְאִימָּךְ", "מָאנִין", "מְסַפְּקָא", "לִי.", "מִילְּתֵיהּ", "הָדָא", "אָמְרָה", "שֶׁקּוֹרְעִין", "עַל", "הַכִּינּוּיִין", "וְשֶׁקּוֹרְעִין", "בַּזְּמַן", "הַזֶּה."]

abbrev stopped (blasphemersMany : Bool) := blasphemersMany

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 33).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 1 = ["יוֹחָנָן."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 7).take 1 = ["יִרְמְיָה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 10).take 3 = ["חִיָיה", "בַּר", "בָּא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 20).take 4 = ["מִשֶׁרָבוּ", "הַגּוֹדְפַנִּים", "פָּסְקוּ", "מִלִּקְרוֹעַ."]) ∧
    (stopped m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b r : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 44).take 6 = ["מְגַדֵּף", "וְהוּא", "קָרַע", "מְגַדֵּף", "וְהוּא", "קָרַע."]) ∧
    (b = 2 → r = b → r = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RendingNowadays
