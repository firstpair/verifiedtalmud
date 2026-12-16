import VerifiedTalmud.Catalog
/-! 5:10:1. The first coordinate is lending the common sieves. The second is helping sort or grind. Before water is added, suspicion concerning the sabbatical year distinguishes the first case from the second. In the second household the assistance ends with addition of water. In the first case the restriction on working together already applied. -/
namespace Talmud.LendingSievesAndHelpingWithDough
open Catalog

def words : List String := ["משנה:", "מַשְׁאֶלֶת", "אִשָּׁה", "לַחֲבֵירָתָהּ", "הַחֲשׁוּדָה", "עַל", "הַשְּׁבִיעִית", "נָפָה", "וּכְבָרָה", "רֵיחַיִים", "וְתַנּוּר.", "אֲבָל", "לֹא", "תָבוֹר", "וְלֹא", "תִטְחוֹן", "עִמָּהּ.", "אֵשֶׁת", "חָבֵר", "מַשְׁאֶלֶת", "לְאֵשֵׁת", "עַם", "הָאָרֶץ", "נָפָה", "וּכְבָרָה", "וּבוֹרֶרֶת", "וְטוֹחֶנֶת", "וּמְרַקֶּדֶת", "עִמָּהּ.", "אֲבָל", "מִשֶּׁתַּטִּיל", "מַיִם", "לֹא", "תִגַּע", "בָּהּ", "שֶׁאֵין", "מְחַזְּקִין", "יְדֵי", "עוֹבְרֵי", "עֲבֵירָה.", "וְכוּלָּן", "לֹא", "אָמְרוּ", "אֶלָּא", "מִפְּנֵי", "דַּרְכֵי", "שָׁלוֹם.", "וּמַחֲזִיקִים", "יְדֵי", "גּוֹיִם", "בַּשְּׁבִיעִית", "אֲבָל", "לֹא", "יְדֵי", "יִשְׂרָאֵל.", "וְשׁוֹאֲלִין", "בִּשְׁלוֹמָן", "מִפְּנֵי", "דַּרְכֵי", "שָׁלוֹם."]

abbrev help1057 (sabbatical water : Bool) := !sabbatical && !water
abbrev activity1057 (sabbatical water : Bool) := (true, help1057 sabbatical water)

theorem textualCase (s : Bool) :
    ((words.drop 7).take 4 = ["נָפָה", "וּכְבָרָה", "רֵיחַיִים", "וְתַנּוּר."] ∧
     (words.drop 11).take 6 = ["אֲבָל", "לֹא", "תָבוֹר", "וְלֹא", "תִטְחוֹן", "עִמָּהּ."] ∧
     (words.drop 25).take 4 = ["וּבוֹרֶרֶת", "וְטוֹחֶנֶת", "וּמְרַקֶּדֶת", "עִמָּהּ."]) ∧
    ((activity1057 s false).1 ≠ (activity1057 s false).2 ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 29).take 11 = ["אֲבָל", "מִשֶּׁתַּטִּיל", "מַיִם", "לֹא", "תִגַּע", "בָּהּ", "שֶׁאֵין", "מְחַזְּקִין", "יְדֵי", "עוֹבְרֵי", "עֲבֵירָה."]) ∧
    (help1057 s false ≠ help1057 s true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LendingSievesAndHelpingWithDough
