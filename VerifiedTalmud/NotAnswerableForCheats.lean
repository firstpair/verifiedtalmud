import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5:1:4–5. A true flag means two kinds share one marking. Rabbi Zeira asks why each kind has its own. A true flag marks a person who deceives. The paragraph attributes the same principle to Rabbi Yose and Rabban Shimon ben Gamliel. -/
namespace Talmud.NotAnswerableForCheats
open Catalog

def paragraph4 : List String := ["רִבִּי", "זְעִירָא", "בָּעֵי", "לָמָּה", "לֵי", "נָן", "אָמְרִין", "כָּל", "אֶחָד", "וְאֶחָד", "לְפִי", "מָה", "שֶׁהוּא.", "כְּהָדָא", "דְתַנֵּי", "אִילָן", "שֶּׁלְהֶקְדֵּשׁ", "סוֹקְרִין", "אוֹתוֹ", "בְסִיקְרָא.", "בָּתֵּי", "עֲבוֹדָה", "זָרָה", "מְפָחֲמִין", "אוֹתָן", "בִּפְחָמִין.", "בַּיִת", "מְנוּגָּע", "נוֹתְנִין", "עָלָיו", "אֶפֶר", "מַקְלֶה.", "מָקוֹם", "הָרוּג", "בְּדָם.", "מָקוֹם", "עֶגְלָה", "עֲרוּפָה", "בַחֲגִורָה", "שֶׁלַּאֲבָנִים.", "וְחָשׁ", "לוֹמַר", "שֶׁמָּא", "אִילָן", "שֶׁהוּא", "מְנַבֵּל", "פֵּירוֹתָיו", "הוּא.", "וְלֹא", "כֵן", "תַּנֵּי", "אִילָן", "שֶׁהוּא", "מְנַבֵּל", "פֵּירוֹתָיו", "סוֹקְרִין", "אוֹתוֹ", "בְסִיקְרָא", "וּמַטְעִינִין", "אוֹתוֹ", "אֲבָנִים", "וּמְבַהֲתִין", "לֵיהּ", "דִּי", "עֲבַד.", "תַמָּן", "דְּלָא", "יַתִּיר", "פֵּירוֹי.", "בְּרַם", "הָכָא", "דְּיַעֲבִד", "כַּתְּחִילָּה.", "רִבִּי", "יוֹנָה", "בָּעֵי", "וְלָמָּה", "לֵי", "נָן", "מָרִין", "חוּט", "בְּחוּט", "שֶּׁלְסִיקְרָא", "זֶכֶר", "לַמִּזְבֵּחַ.", "כֵּיי", "דְתַנִּינָן", "תַּמָּן", "חוּט", "שֶּׁלְסִיקְרָא", "חוֹגְרוֹ", "בְאֶמְצַע", "לְהַבְחִין", "בֵּין", "דָּמִים", "הָעֶלְיוֹנִים", "לַדָּמִים", "הַתַּחְתּוֹנִים.", "תַּנֵּי", "רִבִּי", "חִיָיא", "סוֹקְרִין", "עָלָיו", "בְּסִיקְרָא", "הֶקְדֵּשׁ."]
def paragraph5 : List String := ["רִבִּי", "יוֹסֵי", "וְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אָמְרוּ", "דָּבָר", "אֶחָד.", "כְּמָה", "דְּרִבִּי", "יוֹסֵי", "אָמַר", "אֵין", "אָנוּ", "אַחְרָאִין", "לְרַמָּאִין.", "כֵּן", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "אֵין", "אָנוּ", "אַחְרָאִין", "לְרַמָּאִין.", "מִסְתַּבְּרָא", "רִבִּי", "יוֹסֵי", "יוֹדֵי", "לְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "לֹא", "יוֹדֵי", "לְרִבִּי", "יוֹסֵי.", "רִבִּי", "יוֹסֵי", "יוֹדֵי", "לְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "שֶׁאֵין", "אָנוּ", "אַחְרָאִין", "לְרַמָּאִין.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "לֹא", "יוֹדֵי", "לְרִבִּי", "יוֹסֵי.", "שֶׁאֵין", "דֶּרֶךְ", "חָבֵר", "לְהוֹצִיא", "מִבֵּיתוֹ", "דָּבָר", "שֶׁאֵינוֹ", "מְתוּקָּן."]

def words : List String := paragraph4 ++ paragraph5
abbrev distinguishable (sameMark : Bool) := !sameMark
abbrev answerable (cheat : Bool) := !cheat

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זְעִירָא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 105).take 3 = ["רִבִּי", "יוֹסֵי", "וְרַבָּן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 108).take 3 = ["שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((paragraph4.drop 73).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-chiyya» then decide ((paragraph4.drop 99).take 2 = ["רִבִּי", "חִיָיא"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rabbi-yonah» = true ∧
     participant «rabbi-chiyya» = true) ∧
    ((inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 6 = ["כָּל", "אֶחָד", "וְאֶחָד", "לְפִי", "מָה", "שֶׁהוּא."]) ∧
    (distinguishable s = true ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (participant «rabbi-yonah» = true ∧
     participant «rabbi-chiyya» = true) ∧
    ((inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 118).take 4 = ["אֵין", "אָנוּ", "אַחְרָאִין", "לְרַמָּאִין."]) ∧
    (answerable c = false ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.NotAnswerableForCheats
