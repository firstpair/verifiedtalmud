import VerifiedTalmud.Catalog
/-! 7:2:6. Compare the proposed application of Rabbi Yoḥanan’s analogy with the qualification reported in reply. Only eligibility for the analogy is tested. -/
namespace Talmud.ObservedDepartureCondition
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "הַנִּמְצָא", "בְיַד", "גּוֹי", "כְּנִמְצָא", "בַפַּלַּטְיָא.", "רִבִּי", "לָעְזָר", "בֵּירִבִּי", "חַגַּיי", "הֲוָה", "מְסַמֵּךְ", "לְרִבִּי", "מָנָא.", "חֲמָא", "לְחַד", "אֲרָמַאי", "מְקַטֵּעַ", "מִן", "סוּסֵיהּ", "וּמַפִּיק", "לִבְרָא.", "אֲמַר", "לֵיהּ.", "הָדָא", "הִיא", "דְאָמַר", "רִבִּי", "יוֹחָנָן.", "הַנִּמְצָא", "בְיַד", "גּוֹי", "כְּנִמְצָא", "בַפַּלַּטְיָא.", "אָמַר", "לֵיהּ.", "כֵּן", "אָמַר", "רִבִּי", "יוֹסֵי", "רִבִּי.", "וְהֵן", "שֶׂרָאוּ", "אוֹתוֹ", "יוֹצֵא", "מִמַּקֻּילִין", "שֶׁל", "יִשְׂרָאֵל.", "חַד", "בַּר", "נַשׁ", "בְּצִיפּוֹרִין", "אֲזַל", "בָּעֵי", "מִיזְבוֹן", "קוּפָּד", "מִן", "טַבְּחָא", "וְלָא", "יְהַב", "לֵיהּ.", "אֲמַר", "לֵיהּ", "לְחַד", "רוֹמַיי", "וְאַיְיתִי", "לֵיהּ.", "אֲמַר", "לֵיהּ.", "לָא", "נָסְבִּית", "עַל", "כָּרְחֵיהּ.", "אֲמַר.", "וְלָאו", "בְּשַׂר", "דִּנְבֵילָה", "יְהָבִית", "לֵיהּ.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "מַעֲשֶׂה", "בָא", "לִפְנֵי", "רִבִּי", "וְאָמַר.", "לָא", "כוּלָּא", "מִינֵּיהּ", "מֵיסּוֹר", "מַקֻּילִין", "דְּצִיפּוֹרִין."]

def applies (held seenLeaving : Bool) := held && seenLeaving

def inPassage (p : Person) : Bool :=
  if p = «rebbi-eleazar-b-rebbi-haggai» then decide ((words.drop 8).take 4 = ["רִבִּי", "לָעְזָר", "בֵּירִבִּי", "חַגַּיי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem boundary (h s : Bool) :
    (inPassage «rebbi-eleazar-b-rebbi-haggai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 5 = ["הַנִּמְצָא", "בְיַד", "גּוֹי", "כְּנִמְצָא", "בַפַּלַּטְיָא."] ∧
     (words.drop 43).take 7 = ["וְהֵן", "שֶׂרָאוּ", "אוֹתוֹ", "יוֹצֵא", "מִמַּקֻּילִין", "שֶׁל", "יִשְׂרָאֵל."]) ∧
    (h ≠ applies h s ↔ h = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem required (h : Bool) :
    (inPassage «rebbi-eleazar-b-rebbi-haggai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 5 = ["הָדָא", "הִיא", "דְאָמַר", "רִבִּי", "יוֹחָנָן."] ∧
     (words.drop 43).take 7 = ["וְהֵן", "שֶׂרָאוּ", "אוֹתוֹ", "יוֹצֵא", "מִמַּקֻּילִין", "שֶׁל", "יִשְׂרָאֵל."]) ∧
    (applies h false = false ∧ applies h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ObservedDepartureCondition
