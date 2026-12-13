import VerifiedTalmud.Catalog
/-! 1:1:1. With the width objection removed, the opening rule and Rabbi Yehuda’s position diverge precisely above twenty cubits. At a height of twenty cubits the doorway changes the outcome exactly when width exceeds ten. -/
namespace Talmud.AlleyHeightAndDoorway
open Catalog

def words : List String := ["משנה:", "מָבוֹי", "שֶׁהוּא", "גָבוֹהַּ", "מֵעֶשְׂרִים", "אַמָּה", "יְמַעֵט.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "אֵינוֹ", "צָרִיךְ.", "וְהָרָחָב", "מֵעֶשֶׂר", "אַמּוֹת", "יְמַעֵט.", "אִם", "יֵשׁ", "לוֹ", "צוּרַת", "פֶּתַח", "אַף", "עַל", "פִּי", "שֶׁהוּא", "רָחָב", "מֵעֶשֶׂר", "אַמּוֹת", "אֵינוֹ", "צָרִיךְ", "לְמַעֵט:"]

def lowerOrNarrow (judah door : Bool) (h w : Nat) := (judah = false ∧ 20 < h) ∨ (door = false ∧ 10 < w)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (h w : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 11 = ["מָבוֹי", "שֶׁהוּא", "גָבוֹהַּ", "מֵעֶשְׂרִים", "אַמָּה", "יְמַעֵט.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "אֵינוֹ", "צָרִיךְ."]) ∧
    ((lowerOrNarrow false true h w ∧ ¬lowerOrNarrow true true h w) ↔ 20 < h) := by
  refine ⟨by decide, ?_⟩
  unfold lowerOrNarrow
  simp

theorem consequence (w : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 15 = ["אִם", "יֵשׁ", "לוֹ", "צוּרַת", "פֶּתַח", "אַף", "עַל", "פִּי", "שֶׁהוּא", "רָחָב", "מֵעֶשֶׂר", "אַמּוֹת", "אֵינוֹ", "צָרִיךְ", "לְמַעֵט:"]) ∧
    ((lowerOrNarrow false false 20 w ∧ ¬lowerOrNarrow false true 20 w) ↔ 10 < w) := by
  refine ⟨by decide, ?_⟩
  unfold lowerOrNarrow
  simp

end Talmud.AlleyHeightAndDoorway
