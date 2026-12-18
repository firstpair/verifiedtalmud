import VerifiedTalmud.Catalog
/-! 4:1:3. Model the objection by applying the proposed rule twice to the same handful. A change in its description is the difficulty raised in the text. Limit the amount cases to shortfall and excess. The flag for excess is false for a shortfall. The exact amount is outside this comparison. -/
namespace Talmud.ChangingTheDestinationAfterTaking
open Catalog

def words : List String := ["מַה", "בֵּין", "מוֹצִיא", "מִמֶּנּוּ", "עָלָיו", "מִמּוֹצִיא", "מִּמֶּנּוּ", "עַל", "מָקוֹם", "אַחֶר.", "בְּשָׁעָה", "שֶׁהוּא", "מוֹצִיא", "מִמֶּנּוּ", "עָלָיו", "כָּל", "הַטֵּבֵל", "עָלָה", "בְיָדוֹ.", "וּבְשָׁעָה", "שֶׁהוּא", "מוֹצִיא", "מִמֶּנּוּ", "עַל", "מָקוֹם", "אַחֶר", "מִזֶּה", "וּמִזֶּה", "עָלָה", "בְיָדוֹ.", "וְקַשְׁיָא", "נָטַל", "לְהוֹצִיא", "מִמֶּנּוּ", "עָלָיו", "כָּל", "הַטֶּבֶל", "עָלָה", "בְיָדוֹ", "וְנִמְלַךְ", "לְהוֹצִיא", "מִמֶּנּוּ", "עַל", "מָקוֹם", "אַחֶר", "מִזֶּה", "וּמִזֶּה", "עָלָה", "בְיָדוֹ.", "נָטַל", "לְהוֹצִיא", "מִמֶּנּוּ", "עַל", "מָקוֹם", "אַחֵר", "מִזֶּה", "וּמִזֶּה", "עָלָה", "בְיָדוֹ", "וְנִמְלַךְ", "לְהוֹצִיא", "מִמֶּנּוּ", "עָלָיו", "כָּל", "הַטֵּבֵל", "עָלָה", "בְיָדוֹ.", "פִּיחֵת", "כָּל", "הַטֵּבֵל", "עָלָה", "בְיָדוֹ", "הוֹסִיף", "מִזֶּה", "וּמִזֶּה", "עָלָה", "בְיָדוֹ."]

abbrev allUntithed1831 (elsewhere : Bool) := !elsewhere
abbrev fixed1831 (initial finalDest : Bool) := allUntithed1831 initial == allUntithed1831 finalDest

theorem textualCase (a b : Bool) :
    ((words.drop 39).take 10 = ["וְנִמְלַךְ", "לְהוֹצִיא", "מִמֶּנּוּ", "עַל", "מָקוֹם", "אַחֶר", "מִזֶּה", "וּמִזֶּה", "עָלָה", "בְיָדוֹ."] ∧
     (words.drop 59).take 8 = ["וְנִמְלַךְ", "לְהוֹצִיא", "מִמֶּנּוּ", "עָלָיו", "כָּל", "הַטֵּבֵל", "עָלָה", "בְיָדוֹ."]) ∧
    (fixed1831 a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (elsewhere excess : Bool) :
    ((words.drop 67).take 10 = ["פִּיחֵת", "כָּל", "הַטֵּבֵל", "עָלָה", "בְיָדוֹ", "הוֹסִיף", "מִזֶּה", "וּמִזֶּה", "עָלָה", "בְיָדוֹ."]) ∧
    ((allUntithed1831 elsewhere = !excess) ↔ elsewhere = excess) := by
  refine ⟨by decide, ?_⟩
  cases elsewhere <;> cases excess <;> decide

end Talmud.ChangingTheDestinationAfterTaking
