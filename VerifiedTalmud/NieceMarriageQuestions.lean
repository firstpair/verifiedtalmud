import VerifiedTalmud.Catalog
/-! 13:2:5–6. The flags record the urging and the eventual agreement. The story says he long told the girl to marry another. A true flag means the fine would come from the husband himself, as in the question posed on Rabbi Eliezer’s view. The other question, on Rabbi Yehoshua’s view, concerns another man. -/
namespace Talmud.NieceMarriageQuestions
open Catalog

def paragraph5 : List String := ["אָמַר", "רִבִּי", "אַבָּהוּ.", "מַעֲשֶׂה", "בְּאִמּוֹ", "שֶׁל", "רִבִּי", "לִיעֶזֶר", "שֶׁהָיְתָה", "דוֹחֶקֶת", "בּוֹ", "לַשֵּׂאת", "אֶת", "בַּת", "אֲחוֹתוֹ.", "וְהָיָה", "אוֹמֵר", "לָהּ.", "בִּתִּי.", "לֵכִי", "הִינָּשְׂאי.", "בִּתִּי.", "לֵכִי", "הִינָּשְׂאי.", "עַד", "שֶּׁאָמְרָה", "לוֹ.", "הֲרֵי", "אֲנִי", "שִׁפְחָה", "לְךָ", "לִרְחוֹץ", "רַגְלֵי", "עַבְדֵי", "אֲדֹנִי.", "אַף", "עַל", "פִּי", "כֵן", "כְּנָסָהּ", "וְלֹא", "הִכִּירָהּ", "עַד", "שֶׁהֵבִיאָה", "שְׁתֵּי", "שְׂעָרוֹת."]
def paragraph6 : List String := ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "לִיעֶזֶר.", "מַהוּ", "שֶׁתְּמֵאֵן", "בּוֹ", "וְתִיטּוֹל", "קְנָס", "מִמֶנּוּ.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יְהוֹשֻׁעַ.", "מַהוּ", "שֶׁתְּמֵאֵן", "בּוֹ", "וְתִיטּוֹל", "קְנָס", "מֵאַחֵר.", "מַהוּ", "שֶׁתְּמֵאֵן", "בּוֹ", "וְתַעֲקוֹר", "גִּיטָּהּ", "חֲלָלָה", "וּמַמְזֶרֶת.", "רִבִי", "יִצְחָק", "שָׁאַל.", "מַהוּ", "שֶׁתְּמֵאֵן", "בּוֹ", "וְתַחֲזִיר", "לִמְזוֹנוֹת", "אָבִיהָ.", "פְּשִׁיטָא", "שֶׁאֵינָהּ", "חוֹזֶרֶת", "לִמְזוֹנוֹת", "בַּעֲלָהּ.", "שֶׁכֵּן", "הוּא", "כוֹתֵב", "לָהּ.", "וְאַתְּ", "תְּהַוְיָין", "יָתְבָא", "בְבֵיתִי", "וּמִיתְזַנָה", "מִן", "נִיכְסַיי.", "וְלֵית", "הוּא", "בֵיתָהּ.", "לֹא", "צוּרְכָא", "דְלֹא.", "מַהוּ", "שֶׁתְּמֵאֵן", "בּוֹ", "וְתַחֲזוֹר", "לִמְזוֹנוֹת", "אָבִיהָ."]

def words : List String := paragraph5 ++ paragraph6
abbrev married (urged consented : Bool) := urged && consented
abbrev fineSource (sameMan : Bool) : Nat := if sameMan then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 1 = ["אַבָּהוּ."]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 1 = ["לִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 59).take 1 = ["יְהוֹשֻׁעַ."]) else
  false

theorem textualCase (u c : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 12 = ["מַעֲשֶׂה", "בְּאִמּוֹ", "שֶׁל", "רִבִּי", "לִיעֶזֶר", "שֶׁהָיְתָה", "דוֹחֶקֶת", "בּוֹ", "לַשֵּׂאת", "אֶת", "בַּת", "אֲחוֹתוֹ."]) ∧
    (married u c = true ↔ u = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 50).take 6 = ["מַהוּ", "שֶׁתְּמֵאֵן", "בּוֹ", "וְתִיטּוֹל", "קְנָס", "מִמֶנּוּ."] ∧
     (words.drop 60).take 6 = ["מַהוּ", "שֶׁתְּמֵאֵן", "בּוֹ", "וְתִיטּוֹל", "קְנָס", "מֵאַחֵר."]) ∧
    (fineSource a = fineSource b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NieceMarriageQuestions
