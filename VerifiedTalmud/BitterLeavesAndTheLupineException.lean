import VerifiedTalmud.Catalog
/-! 7:1:8. With no initial food status, sweetening is required for the susceptibility discussed here. Lupines are human food at the outset. The distinction matters before sweetening and motivates the separate Sabbatical discussion. -/
namespace Talmud.BitterLeavesAndTheLupineException
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן", "לוּלָבֵי", "זְרָדִים", "(וְשֶׁל", "עָרְלָה)", "וַעֲלֵי", "לוּף", "שׁוֹטֶה", "אֵין", "מְטַמְּאִין", "טוּמְאַת", "אוֹכְלִין", "עַד", "שֶׁיִּמְתְּקוּ", "לָמָּה", "שֶׁהֵן", "מָרִין.", "וְתוּרְמוֹסִין", "לָאו", "אִינֻּן", "מָרִין", "שַׁנְיָיא", "הִיא", "תוּרְמוֹסִין", "שֶׁעִיקָּרָן", "אוֹכֶל", "אָדָם.", "לֹא", "צוֹרְכָה", "דְלֹא", "שְׁמָעִינָן", "שֶׁאֵין", "קְדוּשַּׁת", "שְׁבִיעִית", "חָלָה", "עֲלֵיהֶן", "עַד", "שֶׁיִּמְתְּקוּ."]

abbrev food510 (inherentlyFood sweetened : Bool) := inherentlyFood || sweetened

theorem textualCase (s : Bool) :
    ((words.drop 6).take 9 = ["וַעֲלֵי", "לוּף", "שׁוֹטֶה", "אֵין", "מְטַמְּאִין", "טוּמְאַת", "אוֹכְלִין", "עַד", "שֶׁיִּמְתְּקוּ"] ∧
     (words.drop 15).take 3 = ["לָמָּה", "שֶׁהֵן", "מָרִין."]) ∧
    (food510 false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 22).take 6 = ["שַׁנְיָיא", "הִיא", "תוּרְמוֹסִין", "שֶׁעִיקָּרָן", "אוֹכֶל", "אָדָם."] ∧
     (words.drop 32).take 7 = ["שֶׁאֵין", "קְדוּשַּׁת", "שְׁבִיעִית", "חָלָה", "עֲלֵיהֶן", "עַד", "שֶׁיִּמְתְּקוּ."]) ∧
    (food510 true s ≠ food510 false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BitterLeavesAndTheLupineException
