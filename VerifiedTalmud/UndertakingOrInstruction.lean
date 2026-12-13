import VerifiedTalmud.Catalog
/-! 2:1:7. Starting with Rabbi Elazar son of Rabbi Yose’s report about tithing, the concluding analogy transfers the supervision distinction between a promise and a request to both tasks. The age explanation and the closing speech-based explanation disagree for a volunteering minor or an adult given an instruction. -/
namespace Talmud.UndertakingOrInstruction
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "שֵׁשֶׁת", "רִבִּי", "לָעְזָר", "בֵּירִבִּי", "יוֹסֵי", "בְּשֵׁם", "רַב", "אָבִין", "הָאוֹמֵר", "לַחֲבֵירוֹ", "אֲנִי", "מְעַשֵּׂר", "עַל", "יָדֶיךָ", "אֵינוֹ", "צָרִיךְ", "לַעֲמוֹד", "עִמּוֹ.", "תַּמָּן", "תַּנִּינָן", "נְתָנוֹ", "בְּאִילָן", "לְמַעֲלָה", "מֵעֲשָׂרָה", "טְפָחִים", "אֵינוֹ", "עֵירוּב.", "לְמַטָּה", "מֵעֲשָׂרָה", "טְפָחִים", "הֲרֵי", "זֶה", "עֵירוּב.", "אָמַר", "רִבִּי", "לָעְזָר", "וְצָרִיךְ", "לַעֲמוֹד", "עִמּוֹ.", "וְהָכָא", "אַתְּ", "אָמַר", "הָכֵין.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "אָדָא", "כַּאן", "בְּגָדוֹל", "כָּאן", "בְּקָטוֹן.", "רִבִּי", "חֲנַנְיָה", "בְשֵׁם", "רִבִּי", "חֲנִינָא", "אֲפִילוּ", "תֵימַר", "כָּאן", "וְכָאן", "בְּגָדוֹל.", "כָּאן", "וְכָאן", "בְּקָטוֹן.", "תַּמָּן", "בְּאוֹמֵר", "לוֹ", "עֲרֵב", "עַל", "יָדַיי.", "בְּרַם", "הָכָא", "בְּאוֹמֵר", "לוֹ", "אֲנִי", "מְעַשֵּׂר", "עַל", "יָדֶיךָ.", "הָדָא", "יָלְפָא", "מִן", "הַהִיא", "וְהַהִיא", "יָלְפָא", "מִן", "הָדָא.", "הָדָא", "יָלְפָא", "מִן", "הַהִיא", "בְּאוֹמֵר", "לוֹ", "אֲנִי", "מְעָרֵב", "עַל", "יָדֶיךָ", "שֶׁאֵינוֹ", "צָרִיךְ", "לַעֲמוֹד", "עִמּוֹ.", "וְהַהִיא", "יָלְפָא", "מִן", "הָדָא", "שֶׁאוֹמֵר", "לוֹ", "עֲשֵּׂר", "עַל", "יָדַיי", "שֶׁהוּא", "צָרִיךְ", "לַעֲמוֹד", "עִמּוֹ."]

def watch (eruv volunteered : Bool) := match eruv, volunteered with
  | true, false => true
  | false, true => false
  | true, true => false
  | false, false => true
def ageTest (adult : Bool) := !adult

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 5).take 4 = ["רִבִּי", "לָעְזָר", "בֵּירִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (v w : Bool) :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 14).take 8 = ["אֲנִי", "מְעַשֵּׂר", "עַל", "יָדֶיךָ", "אֵינוֹ", "צָרִיךְ", "לַעֲמוֹד", "עִמּוֹ."] ∧
     (words.drop 97).take 8 = ["אֲנִי", "מְעָרֵב", "עַל", "יָדֶיךָ", "שֶׁאֵינוֹ", "צָרִיךְ", "לַעֲמוֹד", "עִמּוֹ."] ∧
     (words.drop 111).take 7 = ["עֲשֵּׂר", "עַל", "יָדַיי", "שֶׁהוּא", "צָרִיךְ", "לַעֲמוֹד", "עִמּוֹ."]) ∧
    (watch true v = watch false w ↔ v = w) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases w <;> decide

theorem consequence (adult task v : Bool) :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 52).take 4 = ["כַּאן", "בְּגָדוֹל", "כָּאן", "בְּקָטוֹן."] ∧
     (words.drop 61).take 8 = ["אֲפִילוּ", "תֵימַר", "כָּאן", "וְכָאן", "בְּגָדוֹל.", "כָּאן", "וְכָאן", "בְּקָטוֹן."] ∧
     (words.drop 69).take 6 = ["תַּמָּן", "בְּאוֹמֵר", "לוֹ", "עֲרֵב", "עַל", "יָדַיי."]) ∧
    (ageTest adult ≠ watch task v ↔ adult ≠ v) := by
  refine ⟨by decide, ?_⟩
  cases adult <;> cases task <;> cases v <;> decide

end Talmud.UndertakingOrInstruction
