import VerifiedTalmud.Catalog
/-! 14:3:8. A true flag is the reading “fever,” reported in Rabbi’s name; a false one is Rabbi Abun’s reading. Ninety-nine by gall and one by the hand of Heaven. -/
namespace Talmud.NinetyNineByGall
open Catalog

def words : List String := ["רִבִּי", "חוֹנִיָּא", "יָעֲקֹב", "מֵעֲפַרְתַּים", "בְּשֵׁם", "רִבִּי.", "וְהֵסִיר", "יְי", "מִמְּךָ", "כָּל", "חוֹלִי.", "זוֹ", "שְׂרֵיפָה.", "רִבִּי", "חוּנָה", "וְתַנֵּי", "לָהּ", "בְּשֵׁם", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב.", "וְהֵסִיר", "יְי", "מִמְּךָ", "כָּל", "חוֹלִי.", "זֶה", "רְעָיוֹן.", "דְּאָמַר", "רִבִּי", "אֶלְעָזָר.", "וְנָתַן", "עוֹל", "בַּרְזֶל", "עַל", "צַוָּארֶךָ.", "זֶה", "רְעָיוֹן.", "אָמַר", "רִבִּי", "אָבוּן.", "וְהֵסִיר", "יְי", "מִמְּךָ", "כָּל", "חוֹלִי.", "זֶה", "יֶצֶר", "הָרַע", "שֶׁרֹאשׁוֹ", "מָתוֹק", "וְסוֹפוֹ", "מַר.", "רִבִּי", "תַנְחוּמָא", "בְשֵׁם", "רִבִּי", "אֶלְעָזָר", "רִבִּי", "מְנָחֵמָה", "בְשֵׁם", "רַב.", "וְהֵסִיר", "יְי", "מִמְּךָ", "כָּל", "חוֹלִי.", "זֶה", "הַמָּרָה.", "דְּאָמַר", "רִבִּי", "אֶלְעָזָר.", "תִּשְׁעִים", "וְתִשְׁעָה", "מֵתִים", "בְּמָרָה", "וְאֶחָד", "בִּידֵי", "שָׁמַיִם."]

def teaches (fever : Bool) : Person := if fever then «rabi» else «rabbi-abun-jerusalem»
abbrev total (gall heaven : Nat) : Nat := gall + heaven

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 3).take 3 = ["מֵעֲפַרְתַּים", "בְּשֵׁם", "רִבִּי."]) else
  if p = «rebbi-huna» then decide ((words.drop 13).take 2 = ["רִבִּי", "חוּנָה"]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 39).take 3 = ["אָמַר", "רִבִּי", "אָבוּן."]) else
  if p = «rabbi-tanhuma-b-abba» then decide ((words.drop 54).take 2 = ["רִבִּי", "תַנְחוּמָא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 29).take 3 = ["דְּאָמַר", "רִבִּי", "אֶלְעָזָר."]) else
  if p = «rav» then decide ((words.drop 60).take 3 = ["מְנָחֵמָה", "בְשֵׁם", "רַב."]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-tanhuma-b-abba» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 47).take 6 = ["זֶה", "יֶצֶר", "הָרַע", "שֶׁרֹאשׁוֹ", "מָתוֹק", "וְסוֹפוֹ"]) ∧
    (teaches true = «rabi» ∧ teaches false = «rabbi-abun-jerusalem») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-tanhuma-b-abba» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 73).take 3 = ["תִּשְׁעִים", "וְתִשְׁעָה", "מֵתִים"]) ∧
    (total 99 1 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NinetyNineByGall
