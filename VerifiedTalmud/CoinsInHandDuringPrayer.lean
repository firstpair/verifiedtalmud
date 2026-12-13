import VerifiedTalmud.Catalog
/-! 2:5:7. The opening prayer restriction in Rav Huna’s name and Rabbi Yitzḥak’s custody requirement cannot be imposed on the same hand position simultaneously. The passage distinguishes their contexts. With the alternative positions limited to behind and in front, at least one of the two tests succeeds exactly when coins out of hand are behind the person or coins in hand are bound. This compares the opening rule with the custody rule separately from Rabbi Yasa’s reported practice. -/
namespace Talmud.CoinsInHandDuringPrayer
open Catalog

def words : List String := ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "בְּשֵׁם", "רַב", "חוּנָה", "לֹא", "יַעֲמוֹד", "אָדָם", "וְיִתְפַּלֵּל", "וּמִין", "מַטְבֵּעַ", "בְּיָדוֹ.", "לְפָנָיו", "אָסוּר", "לְאַחֲרָיו", "מוּתָּר.", "רִבִּי", "יָסָא", "הָיָה", "צוֹרְרָן", "וְתוֹפְשָׂן", "בְּיָדוֹ.", "וְּלמִדַּת", "הַדִּין", "אָמַר", "רִבִּי", "יִצְחָק", "וְצַרְתָּ", "הַכֶּסֶף", "בְּיָדְךָ.", "וּבִלְבַד", "בְּיָדְךָ.", "רִבִּי", "יוֹסֵי", "בַּר", "אָבוּן", "הוֹרֵי", "לְרִבִּי", "הִלֵּל", "חַתְנֵיהּ", "כֵּן."]

def prayer (hand front : Bool) := !hand && !front
def custody (hand tied : Bool) := hand && tied

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 0).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  if p = «rav-huna» then decide ((words.drop 6).take 2 = ["רַב", "חוּנָה"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 28).take 2 = ["רִבִּי", "יִצְחָק"]) else
  false

theorem textualCase (h f t : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 8).take 7 = ["לֹא", "יַעֲמוֹד", "אָדָם", "וְיִתְפַּלֵּל", "וּמִין", "מַטְבֵּעַ", "בְּיָדוֹ."] ∧
     (words.drop 15).take 4 = ["לְפָנָיו", "אָסוּר", "לְאַחֲרָיו", "מוּתָּר."] ∧
     (words.drop 30).take 5 = ["וְצַרְתָּ", "הַכֶּסֶף", "בְּיָדְךָ.", "וּבִלְבַד", "בְּיָדְךָ."]) ∧
    ((prayer h f && custody h t) = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> cases t <;> decide

theorem consequence (h f t : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 15).take 4 = ["לְפָנָיו", "אָסוּר", "לְאַחֲרָיו", "מוּתָּר."] ∧
     (words.drop 25).take 8 = ["וְּלמִדַּת", "הַדִּין", "אָמַר", "רִבִּי", "יִצְחָק", "וְצַרְתָּ", "הַכֶּסֶף", "בְּיָדְךָ."]) ∧
    ((prayer h f || custody h t) = true ↔ (h = false ∧ f = false) ∨ (h = true ∧ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> cases t <;> decide

end Talmud.CoinsInHandDuringPrayer
