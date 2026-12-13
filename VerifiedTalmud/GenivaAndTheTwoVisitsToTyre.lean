import VerifiedTalmud.Catalog
/-! 2:8:11. The two reports use the same two-word journey formula but continue with different verbs. Compare the words as transmitted, keeping the two visitors distinct. The first permission follows the travel formula immediately, while the second comes after the discovery and identification of Rabbi Mana. The first report of permission precedes the second visit. -/
namespace Talmud.GenivaAndTheTwoVisitsToTyre
open Catalog

def words : List String := ["תּוּרְמוּסִין", "שֶׁלָּהֶן", "מָה", "הֵן.", "רִבִּי", "אוֹסֵר.", "גָּנִיבָה", "מַתִּיר.", "אָמַר", "רִבִּי.", "אֲנִי", "זָקֵן", "וְהוּא", "זָקֵן.", "אֲנִי", "עֲלַת", "עַל", "לִיבִּי", "לֶאֱסוֹר", "וְהוּא", "עֲלַת", "עַל", "דַּעְתּוֹ", "לְהַתִּיר.", "רִבִּי", "מָנָא", "בַּר", "תַּנְחוּם", "אֲזַל", "לְצוֹר", "וְהִתִּיר", "תּוּרְמוּסִין", "שֶׁלָּהֶן.", "רִבִּי", "חִיָיה", "בַּר", "בָּא", "אֲזַל", "לְצוֹר", "וְאַשְׁכַּח", "לְרִבִּי", "מָנָא", "בַּר", "תַּנְחוּם", "שֶׁהִתִּיר", "תּוּרְמוּסִין", "שֶׁלָּהֶן.", "אֲתַא", "גַבֵּי", "רִבִּי", "יוֹחָנָן.", "אֲמַר", "לֵיהּ.", "מַה", "מַעֲשֶׂה", "אִירַע", "לְיָדָךְ.", "אֲמַר", "לֵיהּ.", "אַשְׁכָּחִית", "לְרִבִּי", "מָנָא", "בַּר", "תַּנְחוּם", "שֶׁהִתִּיר", "תּוּרְמוּסִין", "שֶׁלָּהֶן.", "אָמַר", "לֵיהּ.", "וְלֹא", "פָגַעְתָּ", "בֵיהּ.", "אָמַר", "לֵיהּ.", "אָדָם", "גָּדוֹל", "הוּא", "וְהוּא", "יוֹדֵעַ", "לְמַתֵּק", "אֶת", "הַיָּם", "הַגָּדוֹל.", "אָמַר", "לוֹ.", "לָאו", "בְּנִי.", "חֶשְׁבּוֹן", "מַיִם", "הוּא", "יוֹדֵעַ.", "וּבְשָׁעָה", "שֶׁהַמַּיִם", "מְקַלְּסִין", "אֶת", "בּוֹרְאָן", "הֵן", "מִתְמַתְקִין.", "אָמַר", "רִבִּי", "יִצְחָק", "בַּר", "לָעְזָר.", "בָּא", "לוֹמַר", "גְּנִייוֹ", "וְאָמַר", "שִׁבְחוֹ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "חֶשְׁבּוֹן", "גָּדוֹל", "הוּא.", "רִבִּי", "זַכַּאי", "דַּאֲלֶכְּסַנְדְּרִיאָה", "הֲוָה", "יְדַע", "לָהּ.", "אֲמַר.", "וְאִי", "בָעִית", "יְלַפְתָּהּ", "מִינֵּיהּ."]

def formula := [28, 37]
def permitWords := [30, 44]

def inPassage (p : Person) : Bool :=
  if p = «geniva» then decide ((words.drop 6).take 1 = ["גָּנִיבָה"]) else
  if p = «rebbi-mana-b-tanhum» then decide ((words.drop 24).take 4 = ["רִבִּי", "מָנָא", "בַּר", "תַּנְחוּם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 49).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase  :
    (inPassage «geniva» = true ∧
     inPassage «rebbi-mana-b-tanhum» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 2 = ["גָּנִיבָה", "מַתִּיר."] ∧
     (words.drop 24).take 7 = ["רִבִּי", "מָנָא", "בַּר", "תַּנְחוּם", "אֲזַל", "לְצוֹר", "וְהִתִּיר"] ∧
     (words.drop 33).take 7 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא", "אֲזַל", "לְצוֹר", "וְאַשְׁכַּח"]) ∧
    (let i := 28; let j := 37; (words.drop i).take 2 = (words.drop j).take 2 ∧ words[i+2]? ≠ words[j+2]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «geniva» = true ∧
     inPassage «rebbi-mana-b-tanhum» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 3 = ["וְהִתִּיר", "תּוּרְמוּסִין", "שֶׁלָּהֶן."] ∧
     (words.drop 39).take 8 = ["וְאַשְׁכַּח", "לְרִבִּי", "מָנָא", "בַּר", "תַּנְחוּם", "שֶׁהִתִּיר", "תּוּרְמוּסִין", "שֶׁלָּהֶן."]) ∧
    (((formula.zip permitWords).flatMap fun p => [p.1,p.2]).Pairwise (· < ·) ∧ (formula.zip permitWords).map (fun p => p.2-p.1) = [2,7]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GenivaAndTheTwoVisitsToTyre
