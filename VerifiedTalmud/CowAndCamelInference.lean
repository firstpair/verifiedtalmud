import VerifiedTalmud.Catalog
/-! 5:1:2. Contrast a majority with an independently sufficient case-specific indication. This models two kinds of support without deciding the status of the camel evidence. Under that hypothesis a positive result alone cannot determine whether a majority was accepted. -/
namespace Talmud.CowAndCamelInference
open Catalog

def words : List String := ["הלכה:", "שׁוֹר", "שֶׁנָּגַח", "אֶת", "הַפָּרָה", "כול׳.", "וְכִי", "כָל", "הַפָּרוֹת", "מַפִּילוֹת.", "נְהַלֵּךְ", "בָּהֶן", "אַחַר", "הָרוֹב", "וֶאֱמוֹר.", "מַחְמַת", "נְגִיחָה", "הִפִּילָה.", "זֹאת", "אוֹמֶרֶת", "שֶׁלֹּא", "הִילְּכוּ", "בְּמִידַּת", "הַדִּין", "בַּמָּמוֹן", "אַחַר", "הָרוֹב", "אֶלָּא", "בְּמִיעוּט.", "אָמַר", "רִבִּי", "יוֹסֵי.", "בְּמָקוֹם", "אַחֵר", "הִילְּכוּ", "בְּמִידַּת", "הַדִּין", "בַּמָּמוֹן", "אַחַר", "הָרוֹב.", "כְּהָדָא", "דְתַנֵּי", "רִבִּי", "אָחָא.", "גָּמָל", "הָאוֹחֵר", "בֵּין", "הַגְּמָלִים", "וְנִמְצָא", "שָׁם", "אֶחָד", "מֵת", "חַיָיב.", "בְּיָדוּעַ", "שֶׁזֶּה", "הֲרָגוֹ."]

abbrev infer (majority accepted specific : Bool) := (majority && accepted) || specific

theorem textualCase (m s : Bool) :
    ((words.drop 10).take 5 = ["נְהַלֵּךְ", "בָּהֶן", "אַחַר", "הָרוֹב", "וֶאֱמוֹר."] ∧
     (words.drop 53).take 3 = ["בְּיָדוּעַ", "שֶׁזֶּה", "הֲרָגוֹ."]) ∧
    (infer m true s ≠ infer m false s ↔ m = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (m a : Bool) :
    ((words.drop 32).take 8 = ["בְּמָקוֹם", "אַחֵר", "הִילְּכוּ", "בְּמִידַּת", "הַדִּין", "בַּמָּמוֹן", "אַחַר", "הָרוֹב."]) ∧
    (infer m a true = true ∧ infer m (!a) true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

end Talmud.CowAndCamelInference
