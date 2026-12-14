import VerifiedTalmud.Catalog
/-! 1:1:13–14. The first flag marks judgment under the law of Israel. The second marks conversion after the act. Let m be the extent of the act and t the full measure. The reply sets no minimum. -/
namespace Talmud.NoahideConvertLiability
open Catalog

def paragraph13 : List String := ["אִין", "תֵּימַר", "בְּדִינֵי", "יִשְׂרָאֵל.", "וְנִתְגַּיֵיר", "חַיָיב.", "אִין", "תֵּימַר", "בְּדִינֵיהֶם.", "נִתְגַּיֵיר", "פָּטוּר.", "דְּאָמַר", "רִבִּי", "חֲנִינָה.", "בֶּן", "נֹחַ", "שֶׁקִּילֵּל", "אֶת", "הַשֵּׁם", "נִתְגַּיֵיר", "פָּטוּר.", "מִפְּנֵי", "שֶׁנִּשְׁתַּנֶּה", "דִינוֹ.", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "חֲנִינָה.", "מְנַיִין", "שֶׁבְּנֵי", "נֹחַ", "מוּזְהָרִין", "עַל", "עֲרָיוֹת", "כְּיִשְׂרָאֵל.", "תַּלְמוּד", "לוֹמַר", "וְדָבַק", "בְּאִשְׁתּוֹ.", "וְלֹא", "בְאֶשֶׁת", "חֲבֵירוֹ.", "וְדָבַק", "בְּאִשְׁתּוֹ.", "וְלֹא", "בְזָכוֹר", "וְלֹא", "בִבְהֵמָה.", "רִבִּי", "שְׁמוּאֵל", "רִבִּי", "אַבָּהוּ", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "חֲנִינָה.", "בֶּן", "נֹחַ", "שֶׁבָּא", "עַל", "אִשְׁתּוֹ", "שֶׁלֹּא", "כְדַרְכָּהּ", "נֶהֱרַג.", "מַה", "טַעַם.", "וְדָבַק", "בְּאִשְׁתּוֹ", "וְהָיוּ", "לְבָשָׂר", "אֶחָד.", "מִמָּקוֹם", "שֶׁשְּׁנֵיהֶן", "עוֹשִׂין", "בָּשָׂר", "אֶחָד."]
def paragraph14 : List String := ["רִבִּי", "יוֹסֵי", "בְעָא.", "הַעֲרָיָיה", "בְּזָכוֹר", "מַהוּ.", "הַעֲרָיָיה", "בַּבְּהֵמָה", "מָה", "הִיא.", "וְכָל", "הָעֲרָיוֹת", "לֹא", "מִן", "הַנִּידָּה", "לָמְדוּ.", "זָכוֹר", "מִינָּהּ.", "בְּהֵמָה", "מִינָּהּ.", "עַד", "כְּדוֹן", "בְּיִשְׂרָאֵל.", "בַּגּוֹיִם.", "אָמַר", "רִבִּי", "מָנָא.", "לֹא", "מִינָּהּ.", "וְדָבַק", "בְּאִשְׁתּוֹ.", "וְלֹא", "בְאֶשֶׁת", "חֲבֵירוֹ", "כָּל", "שֶׁהוּא.", "וְדִכְוָותָהּ", "לֹא", "בְזָכוֹר", "וְלֹא", "בִבְהֵמָה", "אֲפִילוּ", "כָּל", "שֶׁהוּא."]

def words : List String := paragraph13 ++ paragraph14
abbrev liable (israelLaw converted : Bool) := israelLaw || !converted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 12).take 2 = ["רִבִּי", "חֲנִינָה."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 24).take 3 = ["רִבִּי", "לָעְזָר", "בְּשֵׁם"]) else
  if p = «rabbi-abahu» then decide ((words.drop 52).take 1 = ["אַבָּהוּ"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 14).take 7 = ["בֶּן", "נֹחַ", "שֶׁקִּילֵּל", "אֶת", "הַשֵּׁם", "נִתְגַּיֵיר", "פָּטוּר."] ∧
     (words.drop 21).take 3 = ["מִפְּנֵי", "שֶׁנִּשְׁתַּנֶּה", "דִינוֹ."]) ∧
    (liable false c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m t : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 109).take 5 = ["וְלֹא", "בְאֶשֶׁת", "חֲבֵירוֹ", "כָּל", "שֶׁהוּא."] ∧
     (words.drop 119).take 3 = ["אֲפִילוּ", "כָּל", "שֶׁהוּא."]) ∧
    (0 < m → m ≤ t → 0 < t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NoahideConvertLiability
