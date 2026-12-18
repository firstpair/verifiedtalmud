import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5:4:2–3. The count of eight is from the text. Holding two at a time is an assumption of the model. Both became lame after demonstrating before Rabbi. The record marks the one who was healed. -/
namespace Talmud.TorchesAndBowing
open Catalog

def paragraph2 : List String := ["הלכה:", "הַחֲסִידִים", "וְאַנְשֵׁי", "הַמַּעֲשֶׂה.", "יֵשׁ", "מֵהֶן", "שֶׁהָיוּ", "אוֹמְרִין.", "אַשְׁרַיִיךְ", "יַלְדּותִי", "שֶׁלֹּא", "בִיַישְׁתָּ", "אֶת", "זִקְנוּתִי.", "אֵילּוּ", "אַנְשֵׁי", "מַעֲשֶׂה.", "וְיֵשׁ", "מֵהֶן", "אוֹמְרִין.", "אַשְׁרַיִיךְ", "זִקְנוּתִי", "שֶׁכִּיפַּרְתְּ", "עַל", "יַלְדּוּתִי.", "אֵילּוּ", "בַעֲלֵי", "תְשׁוּבָה.", "אִילּוּ", "וָאֵילּוּ", "הָיוּ", "אוֹמְרִין.", "אַשְׁרֵי", "מִי", "שֶׁלֹּא", "חָטָא.", "וּמִי", "שֶׁחָטָא", "יִימָּחֵל", "לוֹ.", "הִלֵּל", "הַזָּקֵן", "כַּד", "הֲוֵה", "חֲמִי", "לוֹן", "עָבְרִין", "בְפַחַז", "הֲוָה", "אֲמַר", "לוֹן.", "דַּאֲנָן", "הָכָא", "מָן", "הָכָא.", "וּלְקִילּוּסָן", "הוּא", "צָרִיךְ.", "וְהָכְתִיב", "אֶלֶף", "אַלְפִין", "יְשַׁמְּשׁוּנֵּיהּ", "וְרִיבּוֹא", "ריבְוָון", "קָדָמוֹהִי", "יְקוּמוּן.", "כַּד", "הֲוָה", "חֲמִי", "לוֹן", "עָבְדִין", "בְּכוֹשֶׁר", "הֲוָה", "אֲמַר.", "דִּי", "לָא", "נָן", "הָכָא", "מָאן", "הָכָא.", "שֶׁאַף", "עַל", "פִּי", "שֶׁיֵּשׁ", "לְפָנָיו", "כַּמָּה", "קִילּוּסִין", "חָבִיב", "הוּא", "קִילּוּסָן", "שֶׁלְיִשְׂרָאֵל", "יוֹתֵר", "מִכֹּל.", "מַה", "טַעַם.", "וּנְעִים", "זְמִרוֹת", "יִשְׂרָאֵל.", "יוֹשֵׁב", "תְּהִילּוֹת", "יִשְׂרָאֵל."]
def paragraph3 : List String := ["בֶּן", "יְהוֹצָדָק", "הָיָה", "מִשְׁתַּבֵּחַ", "בִּקְפִיצוֹתָיו.", "אָמְרוּ", "עָלָיו", "עַל", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "שֶׁהָיָה", "מְרַקֵּד", "בִּשְׁמוֹנֶה", "אֲבוּקוֹת", "שֶׁלְזָהָב", "וְלֹא", "הָיָה", "אֶחָד", "מֵהֶן", "נוֹגֵעַ", "(בָּאָרֶץ)", "[בַּחֲבֵרוֹ].", "וּכְשֶׁהָיָה", "כוֹרֵעַ", "הָיָה", "נוֹעֵץ", "גּוֹדְלוֹ", "בָאָרֶץ", "וְכוֹרֵעַ", "וּמִיַּד", "הָיָה", "נִזְקָף.", "אֵי", "זוֹ", "הִיא", "כְרִיעָה", "וְאֵי", "זוֹ", "הִיא", "בְרִיכָה.", "רִבִּי", "חִיָיה", "רַבָּה", "הֶרְאָה", "כְרִיעָה", "לִפְנֵי", "רִבִּי", "[וְנִפְסַח]", "וְנִתְרַפֵּא.", "לֵוִי", "בַּר", "סִיסִי", "הֶרְאָה", "בְרִיכָה", "לִפְנֵי", "רִבִּי", "וְנִפְסַח", "וְלֹא", "נִתְרַפֵּא."]

def words : List String := paragraph2 ++ paragraph3
abbrev healed (p : Person) : Bool := decide (p = «rabbi-chiyya»)

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 40).take 1 = ["הִלֵּל"]) else
  if p = «rabban-shimon-b-gamliel» then decide ((words.drop 110).take 3 = ["שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 144).take 2 = ["חִיָיה", "רַבָּה"]) else
  if p = «rabi» then decide ((words.drop 148).take 2 = ["לִפְנֵי", "רִבִּי"]) else
  if p = «levi-b-sisi» then decide ((words.drop 152).take 3 = ["לֵוִי", "בַּר", "סִיסִי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ben-yehotzadak-leaps» then decide ((paragraph3.drop 0).take 2 = ["בֶּן", "יְהוֹצָדָק"]) else
  false

theorem textualCase (total held : Nat) :
    (participant «ben-yehotzadak-leaps» = true) ∧
    ((inPassage «hillel» = true ∧
     inPassage «rabban-shimon-b-gamliel» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 113).take 5 = ["שֶׁהָיָה", "מְרַקֵּד", "בִּשְׁמוֹנֶה", "אֲבוּקוֹת", "שֶׁלְזָהָב"]) ∧
    (total = 8 → held = 2 → total - held = 6)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (participant «ben-yehotzadak-leaps» = true) ∧
    ((inPassage «hillel» = true ∧
     inPassage «rabban-shimon-b-gamliel» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 146).take 6 = ["הֶרְאָה", "כְרִיעָה", "לִפְנֵי", "רִבִּי", "[וְנִפְסַח]", "וְנִתְרַפֵּא."]) ∧
    (healed «rabbi-chiyya» = true ∧ healed «levi-b-sisi» = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TorchesAndBowing
