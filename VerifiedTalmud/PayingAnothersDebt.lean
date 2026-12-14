import VerifiedTalmud.Catalog
/-! 4:2:1–2. Count the shekel, the debt and the lost object. The debtor may say that he could have appeased the creditor and been forgiven. Rabbi Yose, who answers here, is left unlinked. -/
namespace Talmud.PayingAnothersDebt
open Catalog

def paragraph1 : List String := ["משנה:", "הַמּוּדָר", "הֲנָיָיה", "מֵחֲבֵירוֹ", "שׁוֹקֵל", "לוֹ", "אֶת", "שִׁקְלוֹ", "וּפוֹרֵעַ", "לוֹ", "אֶת", "חוֹבוֹ", "וּמַחֲזִיר", "לוֹ", "אֲבֵידָתוֹ.", "מְקוֹם", "שֶׁנּוֹטְלִין", "עָלֶיהָ", "שָׂכָר", "תִּיפּוֹל", "הֲנָיָיה", "לְהֶקְדֵּשׁ."]
def paragraph2 : List String := ["הלכה:", "הַמּוּדָר", "הֲנָיָיה", "מֵחֲבֵירוֹ", "כול׳.", "רִבִּי", "בָּא", "בַּר", "מָמָל", "בָּעֵי.", "הַפּוֹרֵעַ", "שְׁטַר", "חוֹבוֹ", "שֶׁלַּחֲבֵירוֹ", "שֶׁלֹּא", "מִדַּעְתּוֹ.", "תַּפְלוּגְתָא", "דְּחָנָן", "וּבנֵי", "כֹהֲנִים", "גְּדוֹלִים.", "אָמַר", "רִבִּי", "יוֹסֵי.", "טַעֲמָא", "דִבְנֵי", "כֹהֲנִים", "גְּדוֹלִים.", "תַּמָּן", "לֹא", "עָלַת", "עַל", "דַּעְתָּן", "שֶׁתָּמוּת", "אִשְׁתּוֹ", "בְּרָעָב.", "בְּרַם", "הָכָא", "מְפַיֵיס", "הֲוֵינָא", "לֵיהּ", "וְהוּא", "מוֹחֵל", "לִי.", "הַגַּע", "עַצְמָךְ", "דַהֲוָה", "גַבֵּיהּ", "מַשְׁכּוֹן.", "מְפַיֵיס", "הֲוֵינָא", "לֵיהּ", "וְהוּא", "יְהַב", "לִי", "מַשְׁכּוֹנִי.", "עַד", "כְּדוֹן", "בְּבַעַל", "חוֹב", "שֶׁאֵינוֹ", "דוֹחֵק.", "וַאֲפִילוּ", "בְּבַעַל", "חוֹב", "שֶׁדּוֹחֵק.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "[וְשׁוֹקֵל", "אֶת", "שִׁקלוֹ.", "וְלֹא", "שָׁקַל", "אֵין", "ממַשְׁכְּנִין", "אוֹתוֹ.]", "תֵּדַע", "לָךְ", "שֶׁהוּא", "כֵן.", "דְּתַנִּינָן.", "וּמַקְרִיב", "עָלָיו", "קִינֵּי", "זָבִין", "קִינֵּי", "זָבוֹת", "קִינֵּי", "יוֹלְדוֹת", "חַטָּאוֹת", "וַאֲשָׁמוֹת.", "בְּשֶׁלֹּא", "נִכְנַס", "לְתוֹךְ", "יָדָיו", "כְּלוּם.", "וָכָא", "בְּשֶׁלֹּא", "יַכְנִס", "לְיָדָיו", "כְּלוּם."]

def words : List String := paragraph1 ++ paragraph2
abbrev gained (debtPaid couldAppease : Bool) := debtPaid && !couldAppease

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 27).take 4 = ["רִבִּי", "בָּא", "בַּר", "מָמָל"]) else
  if p = «chanan-ben-avshalom» then decide ((words.drop 39).take 1 = ["דְּחָנָן"]) else
  false

theorem textualCase (s d l : Nat) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «chanan-ben-avshalom» = true ∧
     (words.drop 4).take 11 = ["שׁוֹקֵל", "לוֹ", "אֶת", "שִׁקְלוֹ", "וּפוֹרֵעַ", "לוֹ", "אֶת", "חוֹבוֹ", "וּמַחֲזִיר", "לוֹ", "אֲבֵידָתוֹ."]) ∧
    (s = 1 → d = 1 → l = 1 → s + d + l = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d a : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «chanan-ben-avshalom» = true ∧
     (words.drop 60).take 6 = ["מְפַיֵיס", "הֲוֵינָא", "לֵיהּ", "וְהוּא", "מוֹחֵל", "לִי."]) ∧
    (gained d a = true ↔ d = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.PayingAnothersDebt
