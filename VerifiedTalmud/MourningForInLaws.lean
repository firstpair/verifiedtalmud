import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:5:27. The flag marks a father-in-law or mother-in-law as opposed to other relatives of the spouse. The baraita lists the spouse’s other relatives as well. -/
namespace Talmud.MourningForInLaws
open Catalog

def words : List String := ["הֲרֵי", "שֶׁמֵּת", "חָמִיו", "אוֹ", "חָמוֹתוֹ", "אוֹ", "אֶחָד", "מִקְּרוֹבֵי", "אִשְׁתּוֹ", "אֵינוֹ", "כוֹפָהּ", "לֹא", "לִכְחוֹל", "וְלֹא", "לִפְקוֹס", "אֶלָּא", "נוֹהֵג", "עִמָּהּ", "כְּדֶרֶךְ", "שֶׁהִיא", "נוֹהֶגֶת.", "וְכֵן", "הִיא", "שֶׁמֵּת", "חָמִיהָ", "אוֹ", "חָמוֹתָהּ", "אוֹ", "אֶחָד", "מִקְּרוֹבֵי", "בַעֲלָהּ", "אֵינָהּ", "לֹא", "כוֹחֶלֶת", "וְלֹא", "פוֹקֶסֶת", "אֶלָּא", "נוֹהֵגֶת", "עִמּוֹ", "כְּדֶרֶךְ", "שֶׁהוּא", "נוֹהֵג.", "שְׁמוּאֵל", "אָמַר.", "לֹא", "שָׁנוּ", "אֶלָּא", "חָמִיו", "אוֹ", "חָמוֹתוֹ.", "הָא", "אֶחָד", "כָּל", "הַקְּרוֹבִים", "לֹא.", "רִבִּי", "בָּא", "בַּר", "כֹּהֵן", "אָמַר", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "בְּדָר", "עִמּוֹ.", "קָם", "רִבִּי", "יוֹסֵה", "עִם", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי.", "אָמַר", "לֵיהּ.", "אַתָּה", "שָׁמַעְתָּ", "מִן", "אָבוּךְ", "הָדָא", "מִילְּתָא.", "אָמַר", "לֵיהּ.", "אַבָּא", "לָא", "הֲוָה", "אֲמַר", "כֵן.", "אֶלָּא", "אֲחוֹי", "דְּאִיתְּתֵיהּ", "דְּבַר", "נְחֶמְיָה", "מִית.", "אֲתוֹן", "וּשְׁאֲלוֹן", "לֵיהּ.", "מָהוּ", "לִכְפּוֹת", "אֶת", "הַמִּיטָּה.", "אֲמַר", "לוֹן.", "לֹא", "צָרִיךְ.", "מַהוּ", "לִקְרוֹת", "אֶת", "שְׁמַע", "וּלְהִתְפַּלֵּל.", "אֲמַר", "לֵיהּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "הֲרֵי", "שֶׁהָיָה", "עָסוּק", "עִם", "הַמֵּת", "בַּקֶּבֶר", "וְהִגִּיעָה", "עוֹנַת", "קִרְיַת", "שְׁמַע.", "הֲרֵי", "זֶה", "פוֹרֵשׁ", "לִמְקוֹם", "טַהֲרָה", "וְלוֹבֵשׁ", "אֶת", "תְּפִילָּיו", "וְקוֹרֵא", "אֶת", "שְׁמַע", "וּמִתְפַּלֵּל."]

abbrev shmuelRule (parentInLaw : Bool) := parentInLaw
abbrev baraita (_parentInLaw : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 42).take 2 = ["שְׁמוּאֵל", "אָמַר."]) else
  if p = «rebbi-abba-b-cohen» then decide ((words.drop 56).take 3 = ["בָּא", "בַּר", "כֹּהֵן"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 64).take 3 = ["יוּדָה", "בַּר", "פָּזִי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 69).take 1 = ["יוֹחָנָן."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 73).take 2 = ["רִבִּי", "יוֹסֵה"]) else
  if p = «bar-nehemiah» then decide ((words.drop 98).take 2 = ["דְּבַר", "נְחֶמְיָה"]) else
  false

theorem textualCase (p : Bool) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «bar-nehemiah» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «rebbi-abba-b-cohen» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 44).take 6 = ["לֹא", "שָׁנוּ", "אֶלָּא", "חָמִיו", "אוֹ", "חָמוֹתוֹ."] ∧
     (words.drop 50).take 5 = ["הָא", "אֶחָד", "כָּל", "הַקְּרוֹבִים", "לֹא."]) ∧
    (shmuelRule p = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «bar-nehemiah» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «rebbi-abba-b-cohen» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 4 = ["אוֹ", "אֶחָד", "מִקְּרוֹבֵי", "אִשְׁתּוֹ"]) ∧
    (baraita p ≠ shmuelRule p ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MourningForInLaws
