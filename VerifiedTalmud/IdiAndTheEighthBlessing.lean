import VerifiedTalmud.Catalog
/-! 7:6:4. Represent each blessing by its topic except at the disputed Temple slot. Rabbi Idi’s alternative preserves the count of eight on either reading. The short name alone does not establish his patronymic. Across all indices, including indices beyond the list, the two arrangements differ only at the fifth blessing. -/
namespace Talmud.IdiAndTheEighthBlessing
open Catalog

def words : List String := ["וּמְבָרֶךְ", "עָלֶיהָ", "שְׁמוֹנֶה", "בְּרָכוֹת", "עַל", "הַתּוֹרָה.", "הַבּוֹחֵר", "בַּתּוֹרָה.", "עַל", "הָעֲבוֹדָה.", "שֶׁאוֹתְךָ", "לְבַדְּךָ", "בְּיִרְאָה", "נַעֲבוֹד.", "עַל", "הַהוֹדָיָה.", "הַטּוֹב", "לְךָ", "לְהוֹדוֹת.", "עַל", "מְחִילַת", "הֶעָוֹן.", "מוֹחֵל", "עֲוֹנוֹת", "עַמּוֹ", "יִשְׂרָאֵל", "בְּרַחֲמִים.", "עַל", "הַמִּקְדָּשׁ.", "הַבּוֹחֵר", "בַּמִּקְדָּשׁ.", "וְאָמַר", "רִבִּי", "אִידִי.", "הַשּׁוֹכֵן", "בְּצִיּוֹן.", "וְעַל", "יִשְׂרָאֵל.", "הַבּוֹחֵר", "בְּיִשְׂרָאֵל.", "וְעַל", "הַכֹּהֲנִים.", "הַבּוֹחֵר", "בַּכֹּהֲנִים.", "וְעַל", "שְׁאָר", "תְּפִילָּה", "תְּחִינָּה", "וּבַקָּשָׁה.", "שֶׁעַמְּךָ", "יִשְׂרָאֵל", "צְרִיכִין", "לְהִיוָושֵׁעַ", "לְפָנֶיךָ.", "בָּרוּךְ", "אַתָּה", "יי", "שׁוֹמֵעַ", "תְּפִילָּה."]

def slots (idi : Bool) : List String :=
  ["תורה","עבודה","הודיה","מחילת העון",if idi then "השוכן בציון" else "הבוחר במקדש","ישראל","כהנים","תפילה"]

theorem textualCase (idi : Bool) :
    ((words.drop 0).take 4 = ["וּמְבָרֶךְ", "עָלֶיהָ", "שְׁמוֹנֶה", "בְּרָכוֹת"] ∧
     (words.drop 27).take 9 = ["עַל", "הַמִּקְדָּשׁ.", "הַבּוֹחֵר", "בַּמִּקְדָּשׁ.", "וְאָמַר", "רִבִּי", "אִידִי.", "הַשּׁוֹכֵן", "בְּצִיּוֹן."]) ∧
    ((slots idi).length = 8 ∧ (slots idi)[4]? = some (if idi then "השוכן בציון" else "הבוחר במקדש")) := by
  refine ⟨by decide, ?_⟩
  cases idi <;> decide

theorem consequence (i : Nat) :
    ((words.drop 27).take 4 = ["עַל", "הַמִּקְדָּשׁ.", "הַבּוֹחֵר", "בַּמִּקְדָּשׁ."] ∧
     (words.drop 34).take 4 = ["הַשּׁוֹכֵן", "בְּצִיּוֹן.", "וְעַל", "יִשְׂרָאֵל."]) ∧
    ((slots true)[i]? ≠ (slots false)[i]? ↔ i = 4) := by
  refine ⟨by decide, ?_⟩
  by_cases h : i < 8
  · have k : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [List.getElem?_eq_none (by simp [slots]; omega), List.getElem?_eq_none (by simp [slots]; omega)]
    simp
    omega

end Talmud.IdiAndTheEighthBlessing
