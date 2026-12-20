import VerifiedTalmud.Catalog
/-! 2:6:3. Take the times of leavening and spoiling to be distinct. Exactly one order puts leavening first. The passage leaves ties outside the comparison. In the context of Yishmael’s report from his father about scalding, either order is accepted here for hot water and bran. Compare reversing two distinct times for the poultice. -/
namespace Talmud.TwoOrdersInThePassoverDiscussion
open Catalog

def words : List String := ["בְּשֶׁיֵּשׁ", "בָּהֶן", "שַׁמְנוּנִית.", "מָלוּגְמָא", "שֶׁנִּסְרְחָה.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "זָקוּק", "לְבָעֵר.", "וְאִית", "תַּנָּיֵי", "תַנֵּי.", "אֵין", "זָקוּק", "לְבָעֵר.", "מָאן", "דְּאָמַר.", "זָקוּק", "לְבָעֵר.", "בְּשֶׁנִּתְחַמְּצָה", "וְאַחַר", "כָּךְ", "נִסְרְחָה.", "וּמָאן", "דְּאָמַר.", "אֵינוֹ", "זָקוּק", "לְבָעֵר.", "בְּשֶׁנִּסְרְחָה", "וְאַחַר", "כָּךְ", "נִתְחַמְּצָה."]
def context2s6p2 : List String := ["הלכה:", "תַּנֵּי.", "רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי", "אָמַר", "מִשּׁוּם", "אָבִיו.", "אֵי", "זוֹ", "הִיא", "הַמְּעִיסָּה.", "הַנּוֹתֵן", "חַמִּין", "לְתוֹךְ", "קֶמַח.", "חֲלִיטָה.", "קֶמַח", "לְתוֹךְ", "חַמִּין.", "וְהָכָא", "בֵין", "חַמִּים", "לְתוֹךְ", "מוּרְסָן", "בֵּין", "מוּרְסָן", "לְתוֹךְ", "חַמִּין."]


abbrev remove (leaven spoiled : Nat) := leaven < spoiled
def bran (hotFirst : Bool) := hotFirst || !hotFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((context2s6p2.drop 2).take 4 = ["רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context2s6p2.drop 6).take 3 = ["אָמַר", "מִשּׁוּם", "אָבִיו."]) else
  false

theorem opposedReports (l s : Nat) :
    ((words.drop 3).take 2 = ["מָלוּגְמָא", "שֶׁנִּסְרְחָה."] ∧
     (words.drop 18).take 6 = ["זָקוּק", "לְבָעֵר.", "בְּשֶׁנִּתְחַמְּצָה", "וְאַחַר", "כָּךְ", "נִסְרְחָה."] ∧
     (words.drop 26).take 7 = ["אֵינוֹ", "זָקוּק", "לְבָעֵר.", "בְּשֶׁנִּסְרְחָה", "וְאַחַר", "כָּךְ", "נִתְחַמְּצָה."]) ∧
    (l ≠ s → (¬remove l s ↔ remove s l) ∧ (remove l s → ¬remove s l)) := by
  refine ⟨by decide, ?_⟩
  unfold remove
  omega

theorem changeOfOrder (h : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (context2s6p2.drop 21).take 9 = ["וְהָכָא", "בֵין", "חַמִּים", "לְתוֹךְ", "מוּרְסָן", "בֵּין", "מוּרְסָן", "לְתוֹךְ", "חַמִּין."] ∧
     (words.drop 5).take 11 = ["אִית", "תַּנָּיֵי", "תַנֵּי.", "זָקוּק", "לְבָעֵר.", "וְאִית", "תַּנָּיֵי", "תַנֵּי.", "אֵין", "זָקוּק", "לְבָעֵר."]) ∧
    (bran h = bran (!h) ∧ (remove 1 2 ∧ ¬remove 2 1)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TwoOrdersInThePassoverDiscussion
