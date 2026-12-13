import VerifiedTalmud.Catalog
/-! 1:3:5. On Rav Huna bar Ḥiyya’s report from Rav, Moses represents two offices. Counting him once beside seventy elders gives 71, irrespective of Aaron’s separate ritual role. Counting both offices of Moses separately and counting Aaron as an additional ritual representative overstates the elders-plus-Moses count by two at any council size. -/
namespace Talmud.MosesAndSeventyElders
open Catalog

def words : List String := ["רַב", "הוּנָא", "בַּר", "חִיָיה", "בְשֵׁם", "רַב", "מַיְיתֵי", "לָהּ", "דְּבַר", "תּוֹרָה.", "כְּכֹל", "אֲשֶׁר", "אֲנִי", "מַרְאֶה", "אוֹתְךָ", "אֵת", "תַּבְנִית", "הַמִּשְׁכָּן", "וְאֵת…", "כָּל", "כֵּלָיו", "וְכֵן", "תַּעֲשׂוּ.", "כֵּן", "תַּעֲשׂוּ", "לְדוֹרוֹת.", "מֹשֶׁה", "זֶה", "מֶלֶךְ", "וְנָבִיא.", "אַהֲרֹן", "אֵילּוּ", "אוּרִים", "וְתוּמִּים.", "אֶסְפָה", "לִּי", "שִׁבְעִים", "אִישׁ", "מִזִּקְנֵי", "יִשְׂרָאֵל", "זֶה", "סַנְהֶדְרִין.", "שְׁאַל", "אָבִיךָ", "וְיַגֵּדְךָ", "וגו׳.", "הַשִּׁיר", "וַיֵּלֶךְ", "אַחֲרֵיהֶם", "הוֹשַׁעְיָה", "וַחֲצִי", "שָׂרֵי", "יְהוּדָה.", "תּוֹדוֹת", "וָאַעֲמִידָה", "שְׁתֵּי", "תוֹדֹוֹת", "גְּדוֹלֹוֹת", "וְתַהֲלוּכוֹת", "לַיָּמִין", "מֵעַל", "לַחוֹמָה", "לְשַׁעַר", "הָאַשְׁפּוֹת.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "יוּדָן.", "מַה", "כָתוּב", "מְהַלְּכוֹת", "לֹא", "תַהֲלוּכוֹת.", "אֶלָּא", "בְנִיטָּלוֹת", "עַל", "יְדֵי", "אַחֵר."]

def members (elders extraRoles : Nat) := elders + extraRoles

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chiya» then decide ((words.drop 0).take 4 = ["רַב", "הוּנָא", "בַּר", "חִיָיה"]) else
  if p = «rav» then decide ((words.drop 4).take 2 = ["בְשֵׁם", "רַב"]) else
  if p = «moses» then decide ((words.drop 26).take 1 = ["מֹשֶׁה"]) else
  if p = «aaron» then decide ((words.drop 30).take 1 = ["אַהֲרֹן"]) else
  false

theorem textualCase (e : Nat) :
    (inPassage «rav-huna-b-chiya» = true ∧
     inPassage «rav» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 26).take 4 = ["מֹשֶׁה", "זֶה", "מֶלֶךְ", "וְנָבִיא."] ∧
     (words.drop 30).take 4 = ["אַהֲרֹן", "אֵילּוּ", "אוּרִים", "וְתוּמִּים."] ∧
     (words.drop 34).take 8 = ["אֶסְפָה", "לִּי", "שִׁבְעִים", "אִישׁ", "מִזִּקְנֵי", "יִשְׂרָאֵל", "זֶה", "סַנְהֶדְרִין."]) ∧
    (e = 70 → members e 1 = 71 ∧ members e 2 = 72) := by
  refine ⟨by decide, ?_⟩
  unfold members
  omega

theorem consequence (e : Nat) :
    (inPassage «rav-huna-b-chiya» = true ∧
     inPassage «rav» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 26).take 4 = ["מֹשֶׁה", "זֶה", "מֶלֶךְ", "וְנָבִיא."] ∧
     (words.drop 34).take 8 = ["אֶסְפָה", "לִּי", "שִׁבְעִים", "אִישׁ", "מִזִּקְנֵי", "יִשְׂרָאֵל", "זֶה", "סַנְהֶדְרִין."]) ∧
    (members e 3 = members e 1 + 2) := by
  refine ⟨by decide, ?_⟩
  unfold members
  omega

end Talmud.MosesAndSeventyElders
