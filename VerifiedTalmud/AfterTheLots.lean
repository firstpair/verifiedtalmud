import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4:1:9. The two assigned lots after the draw, with the later qualification about the bull’s blood represented as a separate flag. -/
namespace Talmud.AfterTheLots
open Catalog

def words : List String := ["שְׁנֵי", "שְׂעִירֵי", "יוֹם", "הַכִּיפּוּרִים", "שֶׁשְּׁחָטָן", "בַּחוּץ.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "חַיָיב.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "פָּטוּר.", "אָמַר", "רַב", "חִסְדָּא.", "מָאן", "דְּאָמַר.", "חַיָיב.", "בְּשֶׁקָּרַב", "הַשָּׂעִיר", "הַנַּעֲשֶׂה", "בִפְנִים.", "מָאן", "דְּאָמַר.", "פָּטוּר.", "בְּשֶׁלֹּא", "קָרַב", "הַשָּׂעִיר", "הַנַּעֲשֶׂה", "בַחוּץ.", "אָמַר", "רִבִּי", "יוֹסֵה.", "רַב", "חִסְדָּא", "בָעֵי", "מְדַמָּתָהּ", "לַפֶּסַח", "וְלָא", "דַמְיָא", "אָמַר", "רִבִּי", "מָנָא", "בַּר", "תַּנְחוּם.", "רִבִּי", "לָעְזָר", "וְרִבִּי", "יוֹחָנָן", "תְּרֵיהוֹן", "אָמְרִין.", "פֶּסַח", "שֶׁעִיבֵּרִ", "זְמַנּוֹ", "מֵאֵילָיו", "הָיָה", "מִשְׁתַּנֶּה.", "בְּרַם", "הָכָא", "בִּשְׁחִיטָה", "הוּא", "מִשְׁתַּנֶּה.", "מַאי", "כְדוֹן.", "מָאן", "דְּאָמַר", "חַיָיב.", "סָבְרִין", "מֵימַר.", "הַגְרָלָה", "מְעַכֶּבֶת.", "מָאן", "דְּאָמַר", "פָּטוּר.", "סָבְרִין", "מֵימַר.", "אֵין", "הַגְרָלָה", "מְעַכֶּבֶת", "כְּלוּם", "יֵשׁ", "כָּאן", "לַשֵּׁם", "אֶלָּא", "אֶחָד.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "אֲחוֹי", "דְרִבִּי", "בֶּרֶכְיָה.", "אוֹ", "זֶה", "אוֹ", "זֶה", "מִשֶּׁהִגְרִיל", "חַיָיב", "עַל", "שֶׁלְשֵׁם", "וּפָטוּר", "עַל", "שֶׁלְעַזָּאזֶל.", "אָמַר", "רִבִּי", "בָּא.", "וְהוּא", "שֶׁנָּתַן", "מַתְּנַת", "הַפָּר.", "אֲבָל", "אִם", "לֹא", "נָתַן", "מַתְּנַת", "הַפָּר", "פָּטוּר.", "שֶׁשְּׁחִיטָתוֹ", "שֶׁלְשָׂעִיר", "מְעַכֶּבֶת", "מַתַּן", "דָּמוֹ", "שֶׁלְפָּר."]

def qualified (forLord prior : Bool) := forLord && prior

def inPassage (p : Person) : Bool :=
  if p = «rebbi-samuel-the-brother-of-rebbi-berekhiah1» then decide ((words.drop 88).take 5 = ["רִבִּי", "שְׁמוּאֵל", "אֲחוֹי", "דְרִבִּי", "בֶּרֶכְיָה."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 14).take 3 = ["אָמַר", "רַב", "חִסְדָּא."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 33).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  if p = «rebbi-mana-b-tanhum» then decide ((words.drop 43).take 4 = ["רִבִּי", "מָנָא", "בַּר", "תַּנְחוּם."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 47).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 49).take 2 = ["וְרִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-berekhyah» then decide ((words.drop 91).take 2 = ["דְרִבִּי", "בֶּרֶכְיָה."]) else
  if p = «rabbi-abba» then decide ((words.drop 105).take 2 = ["רִבִּי", "בָּא."]) else
  false

theorem drawn (p : Bool) :
    (participant «rav-chisda» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-mana-b-tanhum» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-berekhyah» = true ∧
     participant «rabbi-abba» = true) ∧
    ((inPassage «rebbi-samuel-the-brother-of-rebbi-berekhiah1» = true ∧
     (words.drop 97).take 7 = ["מִשֶּׁהִגְרִיל", "חַיָיב", "עַל", "שֶׁלְשֵׁם", "וּפָטוּר", "עַל", "שֶׁלְעַזָּאזֶל."] ∧
     (words.drop 107).take 4 = ["וְהוּא", "שֶׁנָּתַן", "מַתְּנַת", "הַפָּר."]) ∧
    (qualified true p ≠ qualified false p ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem narrow (lord prior : Bool) :
    (participant «rav-chisda» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-mana-b-tanhum» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-berekhyah» = true ∧
     participant «rabbi-abba» = true) ∧
    ((inPassage «rebbi-samuel-the-brother-of-rebbi-berekhiah1» = true ∧
     (words.drop 111).take 7 = ["אֲבָל", "אִם", "לֹא", "נָתַן", "מַתְּנַת", "הַפָּר", "פָּטוּר."]) ∧
    (lord ≠ qualified lord prior ↔ lord = true ∧ prior = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases lord <;> cases prior <;> decide

end Talmud.AfterTheLots
