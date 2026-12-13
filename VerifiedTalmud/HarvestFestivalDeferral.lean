import VerifiedTalmud.Catalog
/-! 1:4:7. Index days consecutively. The weekday case stays on its date and the Shabbat case moves to the following day. This models timing alone. Compare the two possible calendars while retaining the separate restriction on harvesting. A coincidence requires adjacent original dates. -/
namespace Talmud.HarvestFestivalDeferral
open Catalog

def words : List String := ["וּבַחֲגִיגָה.", "כָּתוּב", "אֶחַד", "אוֹמֵר.", "וְחַג", "הַקָּצִיר", "בִּכּוּרֵי", "מַעֲשֶׂיךָ.", "וְכָתוּב", "אַחֵר", "אוֹמֵר.", "כָּל", "מְלֶאכֶת", "עֲבוֹדָה", "לֹא", "תַעֲשׂוּ.", "אָמַר", "רִבִּי", "חֲנַנְיָה.", "הָא", "כֵיצַד", "יִתְקַיְימוּ", "שְׁנֵי", "כְתוּבִים.", "בְּשָׁעָה", "שֶׁהוּא", "חָל", "בַּחוֹל", "אַת", "חוֹגֵג", "וְשׁוֹבֵת.", "בְּשָׁעָה", "שֶׁהוּא", "חָל", "בַּשַּׁבָּת", "לְמָחָר", "אַת", "חוֹגֵג", "וְקוֹצֵר.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "וּבִלְבַד", "שִׁיבֳּלִים", "לְעִיסָּתָהּ.", "כְּהָדָא", "דְתַנֵּי.", "לָהֶן", "אִינַשׁ", "דִּיהֶוֵי", "עֲלוֹי", "אָעִין", "וְבִכּוּרִין.", "הָאוֹמֵר.", "הֲרֵי", "עָלַי", "עֵצִים", "לַמִּזְבֵּחַ", "וְגִיזִירִים", "לַמַּעֲרָכָה.", "אָסוּר", "בֶּסְפֶּד", "וּבַתַעֲנִית", "וּמִלְעֲשׂוֹת", "מְלָאכָה", "בוֹ", "בַיּוֹם."]

def occasion (sabbath : Bool) (day : Nat) := if sabbath then day + 1 else day

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 40).take 4 = ["רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 24).take 7 = ["בְּשָׁעָה", "שֶׁהוּא", "חָל", "בַּחוֹל", "אַת", "חוֹגֵג", "וְשׁוֹבֵת."] ∧
     (words.drop 31).take 8 = ["בְּשָׁעָה", "שֶׁהוּא", "חָל", "בַּשַּׁבָּת", "לְמָחָר", "אַת", "חוֹגֵג", "וְקוֹצֵר."]) ∧
    (occasion true d = occasion false d + 1 ∧ occasion false d < occasion true d) := by
  refine ⟨by decide, ?_⟩
  simp [occasion]

theorem consequence (a b : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 35).take 4 = ["לְמָחָר", "אַת", "חוֹגֵג", "וְקוֹצֵר."] ∧
     (words.drop 44).take 3 = ["וּבִלְבַד", "שִׁיבֳּלִים", "לְעִיסָּתָהּ."]) ∧
    (occasion true a = occasion false b ↔ b = a + 1) := by
  refine ⟨by decide, ?_⟩
  simp [occasion, eq_comm]

end Talmud.HarvestFestivalDeferral
