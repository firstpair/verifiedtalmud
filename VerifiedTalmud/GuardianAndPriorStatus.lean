import VerifiedTalmud.Catalog
/-! 4:4:1. In the cases of regained or acquired capacity, Rabbi Meir’s reset and Rabbi Yose’s retention diverge exactly for a previously warned ox undergoing the transition. In the absence of new incidents the pair of rulings after the transition identifies whether the ox had prior warning. Rabbi Yose preserves that information. -/
namespace Talmud.GuardianAndPriorStatus
open Catalog

def words : List String := ["משנה:", "שׁוֹר", "שֶׁל", "פִּיקֵּחַ", "שֶׁנָּגַח", "שׁוֹר", "שֶׁל", "חֵרֵשׁ", "שׁוֹטֶה", "וְקָטָן", "חַיָיב.", "שׁוֹר", "שֶׁל", "חֵרֵשׁ", "שׁוֹטֶה", "וְקָטָן", "שֶׁנָּגַח", "לְשׁוֹר", "שֶׁל", "פִּיקֵּחַ", "פָּטוּר.", "שׁוֹר", "שֶׁל", "חֵרֵשׁ", "שׁוֹטֶה", "וְקָטָן", "שֶׁנָּגחוּ", "מַעֲמִידִין", "לָהֶן", "אֶפִּיטְרוֹפּוֹס", "וּמְעִידִין", "בָּהֶן", "בִּפְנֵי", "אֶפִּיטְרוֹפּוֹס.", "נִתְפַּקַּה", "הַחֵרֵשׁ", "נִשְׁתַּפָּה", "הַשּׁוֹטֶה", "וְהִגְדִּיל", "הַקָּטָן", "חָזַר", "לְתַמּוּתוֹ", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "הֲרֵי", "הוּא", "בְחֶזְקָתוֹ.", "שּׁוֹר", "הָאִצְטַדִין", "אֵינוֹ", "חַיָיב", "מִיתָה", "שֶׁנֶּאֱמַר", "כִּי", "יִגַּח", "וְלֹא", "שֶׁיַּגִּיחוּהוּ", "אֲחֵרִים."]

def warned (teacher : Person) (prior transition : Bool) := prior && (!transition || decide (teacher = «rabbi-yose-b-chalafta»))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 43).take 2 = ["רִבִּי", "מֵאִיר."]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 45).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (w t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 34).take 11 = ["נִתְפַּקַּה", "הַחֵרֵשׁ", "נִשְׁתַּפָּה", "הַשּׁוֹטֶה", "וְהִגְדִּיל", "הַקָּטָן", "חָזַר", "לְתַמּוּתוֹ", "דִּבְרֵי", "רִבִּי", "מֵאִיר."] ∧
     (words.drop 45).take 6 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר", "הֲרֵי", "הוּא", "בְחֶזְקָתוֹ."]) ∧
    (warned «rabbi-meir» w t ≠ warned «rabbi-yose-b-chalafta» w t ↔ w = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 40).take 5 = ["חָזַר", "לְתַמּוּתוֹ", "דִּבְרֵי", "רִבִּי", "מֵאִיר."] ∧
     (words.drop 48).take 3 = ["הֲרֵי", "הוּא", "בְחֶזְקָתוֹ."]) ∧
    ((warned «rabbi-meir» a true, warned «rabbi-yose-b-chalafta» a true) = (warned «rabbi-meir» b true, warned «rabbi-yose-b-chalafta» b true) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GuardianAndPriorStatus
