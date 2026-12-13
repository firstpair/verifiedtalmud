import VerifiedTalmud.Catalog
/-! 7:5:5. The first reading excludes fourth-year produce from the added fifth. Reading the doubled verb to cover both redemptions changes that application alone. In this comparison, second tithe is the only category for which both readings include the added fifth. -/
namespace Talmud.TwoReadingsOfFourthYearRedemption
open Catalog

def words : List String := ["תַּנִּי", "רִבִּי", "אַיְיבוּ", "בַּר", "נַגַּרִי", "קוֹמֵי", "רִבִּי", "לָא", "דְּרִבִּי", "יִשְׁמָעֵאל", "אִם", "גָּאֹל", "יִגְאַל", "אִישׁ", "מִמַּעַשְׂרוֹ", "חֲמשִּׁיתוֹ", "יוֹסֵף", "עָלָיו.", "פְּרָט", "לְנֶטַע", "רְבָעִי", "שֶׁאֵין", "חַיָיבִין", "עָלָיו", "חוֹמֶשׁ.", "וְחָזַר", "וְתַנָּא", "קוֹמוֹי", "שְׁתֵּי", "גְאוּלּוֹת", "הֵן", "אַחַת", "לְמַעֲשֵׂר", "שֵׁנִי", "וְאַחַת", "לְנֶטַע", "רְבָעִי."]

def earlier (fourth : Bool) := !fourth
def later (fourth : Bool) := !fourth || fourth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 9).take 1 = ["יִשְׁמָעֵאל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 18).take 7 = ["פְּרָט", "לְנֶטַע", "רְבָעִי", "שֶׁאֵין", "חַיָיבִין", "עָלָיו", "חוֹמֶשׁ."] ∧
     (words.drop 28).take 9 = ["שְׁתֵּי", "גְאוּלּוֹת", "הֵן", "אַחַת", "לְמַעֲשֵׂר", "שֵׁנִי", "וְאַחַת", "לְנֶטַע", "רְבָעִי."]) ∧
    (earlier f ≠ later f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 3 = ["חֲמשִּׁיתוֹ", "יוֹסֵף", "עָלָיו."] ∧
     (words.drop 31).take 6 = ["אַחַת", "לְמַעֲשֵׂר", "שֵׁנִי", "וְאַחַת", "לְנֶטַע", "רְבָעִי."]) ∧
    ((earlier f = true ∧ later f = true) ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoReadingsOfFourthYearRedemption
