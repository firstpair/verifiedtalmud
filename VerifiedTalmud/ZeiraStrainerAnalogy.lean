import VerifiedTalmud.Catalog
/-! 20:1:4. Rabbi Zeira’s physical comparison pairs straining with sifting. The later comparison of exceptions pairs straining with selecting as in Shmuel’s report. Only explicitly stated parallels count. No different candidate in this three-way comparison matches straining in both stated respects. -/
namespace Talmud.ZeiraStrainerAnalogy
open Catalog

def words : List String := ["רִבִּי", "זְעִירָה", "רַב", "חִיָיה", "בַּר", "אַשִּׁי", "בְשֵׁם", "שְׁמוּאֵל.", "הַמְשַׁמֵּר", "חַיָיב", "מִשּׁוּם", "בּוֹרֵר.", "אָמַר", "רִבִּי", "זְעִירָא.", "לֹא", "מִסְתַּבְּרָא", "אֶלָּא", "מִשׁוּם", "מְרַקֵּיד.", "רִבִּי", "יוֹסֵי", "וְרִבִּי", "יוֹנָה", "תְּרֵיהוֹן", "אָמְרִין.", "בְּקַדְמִיתָא", "הֲוִינָן", "אָמְרִין.", "יְאוּת", "אָמַר", "רִבִּי", "זְעִירָא.", "מַה", "הַמְרַקֵּד", "קֶמַח", "לְמַטָּן", "וְסוֹלֵת", "לְמַעֲלָן.", "אַף", "הַמְשַׁמֵּר", "יַיִן", "לְמַטָּן", "וּשְׁמָרִים", "לְמַעֲלָן.", "וְלֹא", "הֲוִינָן", "אָמְרִין", "כְּלוּם.", "לָמָּה.", "שֶׁהוּתָר", "מִכְּלָל", "בְּרֵירָה", "וְהוּתָר", "מִכְּלָל", "שִׁימּוּר.", "הוּתָּר", "מִכְּלָל", "בְּרֵירָה", "בּוֹרֵר", "כְּדַרְכּוֹ", "בְּחֵיקוֹ", "וּבְתַמְחוּי.", "הוּתָר", "מִכְּלָל", "שִׁימּוּר", "נוֹתְנִין", "לַתְּלוּיָה", "בְּיוֹם", "טוֹב.", "וְלֹא", "הוּתָר", "מִכְּלָל", "הַרְקָדָה.", "דָּמַר", "רִבִּי", "חֲנִינָה", "בְּרוֹקֶה", "בְשֵׁם", "רַב", "יְהוּדָה.", "אֵין", "שׁוֹנִין", "אֶת", "הַקֶּמַח", "אֲבָל", "מַרְקִידִין", "לַאֲחוֹרֵי", "נָפָה.", "אִין", "תֵּימַר.", "מִשּׁוּם", "מְרַקֵּיד", "הוּא.", "יְהֵא", "אָסוּר.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "וּדְלֹא", "כְּרִבִּי", "יוּדָה.", "דְּתַנֵּי", "בְשֵׁם", "רִבִּי", "יוּדָה.", "אַף", "מַכְשִׁירֵי", "אוֹכֶל", "נֶפֶשׁ", "הִתִּירוּ.", "בְּעַיָיא", "דָא", "מִילְּתָא.", "מָהוּ", "לְשַׁנּוֹת", "קֶמַח", "לַאֲחוֹרֵי", "הַנָּפָה", "כְּרַבָּנִן."]

inductive Task where | select | strain | sift deriving DecidableEq
def hasException (t : Task) := t ≠ .sift
def hasLowerProduct (t : Task) := t ≠ .select

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רִבִּי", "זְעִירָה"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 2).take 4 = ["רַב", "חִיָיה", "בַּר", "אַשִּׁי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 2 = ["בְשֵׁם", "שְׁמוּאֵל."]) else
  if p = «rabbi-yonah» then decide ((words.drop 22).take 2 = ["וְרִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (t : Task) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 33).take 12 = ["מַה", "הַמְרַקֵּד", "קֶמַח", "לְמַטָּן", "וְסוֹלֵת", "לְמַעֲלָן.", "אַף", "הַמְשַׁמֵּר", "יַיִן", "לְמַטָּן", "וּשְׁמָרִים", "לְמַעֲלָן."] ∧
     (words.drop 50).take 6 = ["שֶׁהוּתָר", "מִכְּלָל", "בְּרֵירָה", "וְהוּתָר", "מִכְּלָל", "שִׁימּוּר."] ∧
     (words.drop 70).take 4 = ["וְלֹא", "הוּתָר", "מִכְּלָל", "הַרְקָדָה."]) ∧
    ((hasException t ∧ hasLowerProduct t) ↔ t = .strain) := by
  refine ⟨by decide, ?_⟩
  cases t <;> unfold hasException hasLowerProduct <;> decide

theorem consequence (t : Task) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 8).take 4 = ["הַמְשַׁמֵּר", "חַיָיב", "מִשּׁוּם", "בּוֹרֵר."] ∧
     (words.drop 15).take 5 = ["לֹא", "מִסְתַּבְּרָא", "אֶלָּא", "מִשׁוּם", "מְרַקֵּיד."] ∧
     (words.drop 50).take 6 = ["שֶׁהוּתָר", "מִכְּלָל", "בְּרֵירָה", "וְהוּתָר", "מִכְּלָל", "שִׁימּוּר."]) ∧
    (t ≠ .strain → ¬ ((hasException t ↔ hasException .strain) ∧ (hasLowerProduct t ↔ hasLowerProduct .strain))) := by
  refine ⟨by decide, ?_⟩
  cases t <;> unfold hasException hasLowerProduct <;> decide

end Talmud.ZeiraStrainerAnalogy
