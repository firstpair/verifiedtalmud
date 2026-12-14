import VerifiedTalmud.Catalog
/-! 1:1:14. Represent the two examples by complementary flags. This is a comparison within the discussion, subject to Abbahu’s reservation about practice. When practical authorization is withheld, a favorable analytical distinction alone does not supply it. -/
namespace Talmud.ZeiraIntentionalBoundary
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "טֶוטְרַפֻּלִיּוֹת", "שֶׁבִּכְּרָמִים", "אָסוּר", "לְטַלְטֵל", "תַּחְתֵּיהֶן", "מִפְּנֵי", "שֶׁהֵן", "סוֹף", "תִּקְרָה", "וְאֵין", "סוֹף", "תִּקְרָה", "מַצִּיל", "מִשֵּׁם", "[פֵּיאָה].", "אָמַר", "רִבִּי", "פִּינְחָס.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יִרְמְיָה", "בְּאַרְבַּע", "עֲמוּדִים", "וַעֲלֵיהֶם", "אַרְבָּעָה", "פִּיסְטֻלִיּוֹת.", "וְהִתִּיר", "לְטַלְטֵל", "תַּחְתֵּיהֶן", "מִשֵּׁם", "פֵּיאָה.", "רִבִּי", "בּוּן", "וְרִבִּי", "בּוּן", "בְּעוֹן", "קוֹמֵי", "רִבִּי", "זְעִירָא.", "פֵּיאָה", "מָהוּ", "שֶׁתַּצִּיל", "בְּסוּכָּה.", "אָמַר", "לוֹן.", "פֵּיאָה", "מַצֶּלֶת", "בְּסוּכָּה.", "סוֹף", "סְכָךְ", "מָהוּ", "שֶׁיַּצִּיל", "בְּסוּכָּה.", "אָמַר", "לוֹן.", "אֵין", "סוֹף", "סְכָךְ", "מַצִּיל", "בְּסוּכָּה.", "מַה", "בֵין", "זֶה", "לָזֶה.", "זֶה", "נַעֲשֶׂה", "לְכָךְ.", "וְזֶה", "אֵינוֹ", "נַעֲשֶׂה", "לְכָךְ.", "אָמַר", "רִבִּי", "אַבָּהוּ.", "כָּל", "אִילֵּין", "מִילַּיָּא", "לְעִנְיַין", "מַשָּׂא", "וּמַתָּן.", "הָא", "לְהוֹרוֹת", "אָסוּר", "לְהוֹרוֹת.", "מָה", "אִם", "סוּכָּה", "קַלָּה", "אַתְּ", "אָמַר", "אָסוּר.", "שַׁבָּת", "הַחֲמוּרָה", "לֹא", "כָל", "שֶׁכֵּן.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בְעָא", "קוֹמֵי", "רִבִּי", "זְעוּרָה.", "מָאן", "תַּנָּא.", "פֵּיאָה", "מַצֶּלֶת.", "לֹא", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי.", "אָמַר", "לֵיהּ.", "אַדָּהִי", "תַנָּאּ."]

abbrev constructedEdge (builtForPurpose incidental : Bool) := builtForPurpose && !incidental

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 45).take 1 = ["זְעִירָא."]) else
  if p = «rabbi-abahu» then decide ((words.drop 80).take 1 = ["אַבָּהוּ."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 52).take 3 = ["פֵּיאָה", "מַצֶּלֶת", "בְּסוּכָּה."] ∧
     (words.drop 62).take 5 = ["אֵין", "סוֹף", "סְכָךְ", "מַצִּיל", "בְּסוּכָּה."] ∧
     (words.drop 71).take 7 = ["זֶה", "נַעֲשֶׂה", "לְכָךְ.", "וְזֶה", "אֵינוֹ", "נַעֲשֶׂה", "לְכָךְ."]) ∧
    (constructedEdge b (!b) = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b i authorized : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 81).take 6 = ["כָּל", "אִילֵּין", "מִילַּיָּא", "לְעִנְיַין", "מַשָּׂא", "וּמַתָּן."] ∧
     (words.drop 87).take 4 = ["הָא", "לְהוֹרוֹת", "אָסוּר", "לְהוֹרוֹת."]) ∧
    ((constructedEdge b i = true ∧ (constructedEdge b i && authorized) = false) ↔ b = true ∧ i = false ∧ authorized = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases i <;> cases authorized <;> decide

end Talmud.ZeiraIntentionalBoundary
