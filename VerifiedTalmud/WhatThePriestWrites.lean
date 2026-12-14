import VerifiedTalmud.Catalog
/-! 2:3:1. A true flag marks a verse of narration or instruction, such as the one saying that the priest adjures the woman. Count the verses written. The first opinion writes what Rabbi Yehuda writes and more; Rabbi Yosei writes without a break. -/
namespace Talmud.WhatThePriestWrites
open Catalog

def words : List String := ["משנה:", "בָּא", "לוֹ", "לִכְתוֹב", "אֶת", "הַמְּגִילָּה", "מֵאֵי", "זֶה", "מָקוֹם", "הוּא", "כוֹתֵב.", "אִם", "לֹא", "שָׁכַב", "אִישׁ", "אוֹתָךְ", "וְאַתְּ", "כִּי", "שָׂטִית", "תַּחַת", "אִישֵׁךְ", "וגו׳.", "וְאֵינוֹ", "כוֹתֵב", "וְהִשְׁבִּיעַ", "הַכֹּהֵן", "אֶת", "הָאִשָּׁה", "בִּשְׁבוּעַת", "הָאָלָה.", "וְכוֹתֵב", "יִתֵּן", "יי", "אוֹתָךְ", "לְאָלָה", "וְלִשְׁבוּעָה", "בְתוֹךְ", "עַמֵּךְ", "בְּתֵת", "יי", "אֶת", "יְרֵכֵךְ", "נוֹפֶלֶת", "וְאֶת", "בִּטְנֵךְ", "צָבָה.", "וּבָאוּ", "הַמַּיִם", "הַמְאָרְרִים", "הָאֵלֶּה", "בְּמֵעַיִךְ", "לַצְבּוֹת", "בֶּטֶן", "וְלַנְפִּיל", "יָרֵךְ.", "וְאֵינוֹ", "כוֹתֵב", "וְאָמְרָה", "הָאִשָּׁה", "אָמֵן", "אָמֵן.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "לֹא", "הָיָה", "מַפְסִיק.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "כָּל", "עַצְמוֹ", "אֵינוֹ", "כוֹתֵב", "אֶלָּא", "יִתֵּן", "יי", "אוֹתָךְ", "לְאָלָה", "וְלִשְׁבוּעָה", "בְּתוֹךְ", "עַמֵּךְ", "בְּתֵת", "יי", "אֶת", "יְרֵכֵךְ", "נוֹפֶלֶת", "וְאֶת", "בִּטְנֵךְ", "צָבָה.", "וּבָאוּ", "הַמַּיִם", "הַמְאָרְרִים", "הָאֵלֶּה", "בְּמֵעַיִיךְ", "וגו׳.", "וְאֵינוֹ", "כוֹתֵב", "וְאָמְרָה", "הָאִשָּׁה", "אָמֵן", "אָמֵן."]

abbrev written (instruction : Bool) := !instruction

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 61).take 3 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 67).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 6 = ["וְאֵינוֹ", "כוֹתֵב", "וְהִשְׁבִּיעַ", "הַכֹּהֵן", "אֶת", "הָאִשָּׁה"]) ∧
    (written i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (first y extra : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 67).take 12 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "כָּל", "עַצְמוֹ", "אֵינוֹ", "כוֹתֵב", "אֶלָּא", "יִתֵּן", "יי", "אוֹתָךְ", "לְאָלָה"]) ∧
    (first = y + extra → extra > 0 → y < first) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WhatThePriestWrites
