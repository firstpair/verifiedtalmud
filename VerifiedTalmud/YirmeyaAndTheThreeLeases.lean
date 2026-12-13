import VerifiedTalmud.Catalog
/-! 2:2:3. Rabbi Yose challenges Rabbi Yirmeya with leases of an animal, a ship and a house. Even granting the accompaniment explanation for both movable cases, the application of that explanation to all three depends on co-residence. Testing the argument rather than a final ruling, omitting the third case changes whether all the examples are explained exactly if both earlier replies work but co-residence fails. -/
namespace Talmud.YirmeyaAndTheThreeLeases
open Catalog

def words : List String := ["בְּתוֹךְ", "הַפֶּסַח", "מָהוּ.", "רִבִּי", "יִרְמְיָה", "אָמַר.", "מוּתָּר.", "רִבִּי", "יוֹסֵה", "אָמַר.", "אָסוּר.", "הָתִיב", "רִבִּי", "יוֹסֵה.", "וְהָתַנֵּי.", "לֹא", "יַשְׂכִּיר", "יִשְׂרָאֵל", "אֶת", "בְּהֶמְתּוֹ", "לְגוֹי", "לְהָבִיא", "עָלֶיהָ", "חָמֵץ.", "פָּתַר", "לָהּ.", "בְּבָא", "עִמּוֹ.", "וְהָתַנֵּי.", "לֹא", "יַשְׂכִּיר", "יִשְׂרָאֵל", "אֶת", "סְפִינָתוֹ", "לְגוֹי", "לְהָבִיא", "עָלֶיהָ", "חָמֵץ.", "פָּתַר", "לָהּ.", "בְּבָא", "עִמּוֹ.", "וְהָא", "תַנֵּי.", "לֹא", "יַשְׂכִּיר", "יִשְׂרָאֵל", "אֶת", "בֵּיתוֹ", "לְגוֹי", "לִיתֵּן", "בְּתוֹכוֹ", "חָמֵץ.", "אִית", "לָךְ", "מֵימַר.", "בְּדָר", "עִמּוֹ."]

def answered (withAnimal withShip coResidence : Bool) := withAnimal && withShip && coResidence

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 3).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 7).take 2 = ["רִבִּי", "יוֹסֵה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 15).take 9 = ["לֹא", "יַשְׂכִּיר", "יִשְׂרָאֵל", "אֶת", "בְּהֶמְתּוֹ", "לְגוֹי", "לְהָבִיא", "עָלֶיהָ", "חָמֵץ."] ∧
     (words.drop 29).take 9 = ["לֹא", "יַשְׂכִּיר", "יִשְׂרָאֵל", "אֶת", "סְפִינָתוֹ", "לְגוֹי", "לְהָבִיא", "עָלֶיהָ", "חָמֵץ."] ∧
     (words.drop 26).take 2 = ["בְּבָא", "עִמּוֹ."]) ∧
    (answered true true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a s c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 44).take 9 = ["לֹא", "יַשְׂכִּיר", "יִשְׂרָאֵל", "אֶת", "בֵּיתוֹ", "לְגוֹי", "לִיתֵּן", "בְּתוֹכוֹ", "חָמֵץ."] ∧
     (words.drop 53).take 5 = ["אִית", "לָךְ", "מֵימַר.", "בְּדָר", "עִמּוֹ."]) ∧
    (answered a s c ≠ (a && s) ↔ a = true ∧ s = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> cases c <;> decide

end Talmud.YirmeyaAndTheThreeLeases
