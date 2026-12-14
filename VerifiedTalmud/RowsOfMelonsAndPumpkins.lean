import VerifiedTalmud.Catalog
/-! 3:4:1. The number counts the rows of each kind planted side by side. Two rows of each are permitted; a single row of each is forbidden. The first flag says Rebbi Eliezer’s view is followed; the second that the extra row of melons is planted. Rebbi Eliezer permits that arrangement and the Sages forbid it. -/
namespace Talmud.RowsOfMelonsAndPumpkins
open Catalog

def words : List String := ["משנה:", "הַנּוֹטֵעַ", "שְׁתֵּי", "שׁוּרוֹת", "שֶׁל", "קִישּׁוּאִין", "שְׁתֵּי", "שׁוּרוֹת", "שֶׁל", "דִּילּוּעִין", "שְׁתֵּי", "שׁוּרוֹת", "שֶׁל", "פּוּל", "הַמִּצְרִי", "מוּתָּר.", "שׁוּרָה", "שֶׁל", "קִישּׁוּאִין", "שׁוּרָה", "שֶׁל", "דִּילּוּעִין", "שׁוּרָה", "שֶׁל", "פּוּל", "הַמִּצְרִי", "אָסוּר.", "שׁוּרָה", "שֶׁל", "קִישּׁוּאִין", "שֶׁל", "דִּילּוּעִין", "שֶׁל", "פּוּל", "הַמִּצְרִי", "וְשׁוּרָה", "שֶׁל", "קִישּׁוּאִין", "רִבִּי", "לִיעֶזֶר", "מַתִּיר", "וַחֲכָמִים", "אוֹסְרִין.", "נוֹטֵעַ", "אָדָם", "קִישּׁוּת", "וּדְלַעַת", "לְתוֹךְ", "גּוּמָא", "אַחַת", "וּבִלְבַד", "שֶׁתְּהֵא", "זוֹ", "נוֹטָה", "לְצַד", "זוֹ", "וְזוֹ", "נוֹטָה", "לְצַד", "זוֹ.", "(וְנוֹטֵעַ", "שֵׂעָר", "שֵׁל", "זוֹ", "לְכָאן", "וְשֵׁל", "זוֹ", "לְכָאן.", "שֶׁכֵּן", "מַה", "שֶׁאָסְרוּ", "חֲכָמִים", "לֹא", "גָזְרוּ", "אֶלָּא", "מִפְּנֵי", "מַרְאִית", "הָעַיִן.)"]

abbrev rowsAllowed (rowsEach : Nat) : Prop := 2 ≤ rowsEach
abbrev extraRowAllowed (followsEliezer extraMelonRow : Bool) : Bool := followsEliezer && extraMelonRow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 38).take 3 = ["רִבִּי", "לִיעֶזֶר", "מַתִּיר"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 9 = ["הַנּוֹטֵעַ", "שְׁתֵּי", "שׁוּרוֹת", "שֶׁל", "קִישּׁוּאִין", "שְׁתֵּי", "שׁוּרוֹת", "שֶׁל", "דִּילּוּעִין"]) ∧
    (rowsAllowed k ↔ k ≠ 0 ∧ k ≠ 1) := by
  refine ⟨by decide, ?_⟩
  unfold rowsAllowed
  omega

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 38).take 4 = ["רִבִּי", "לִיעֶזֶר", "מַתִּיר", "וַחֲכָמִים"]) ∧
    (extraRowAllowed e true = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RowsOfMelonsAndPumpkins
