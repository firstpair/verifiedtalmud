import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4:5:19. Eighty thousands. The flags mark eating the salted fish and opening an inflated waterskin. Having eaten salt, each opened a skin full of air, which choked him. -/
namespace Talmud.EightyThousandYoungPriestsFled
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "שְׁמוֹנִים", "אֶלֶף", "פִּירְחֵי", "כְהוּנָּה", "(בָקֵעוּ)", "[בָּרְחוּ]", "לְתוֹךְ", "חַיָילוֹתָיו", "שֶׁלְנְבוּכַד", "נֶצַר.", "וְהָלְכוּ", "לָהֶן", "אֶצֶל", "יִשְׁמְעֵאלִים.", "אָמְרוּן", "לוֹן.", "הָבוּ", "לָן", "נִישְׁתֵּי", "דַּאֲנָן", "צָהֵיי.", "הֵבִיאוּ", "לִפְנֵיהֶן", "מִינֵי", "מְלוחִים", "וְנוֹדוֹת", "נְפוּחוֹת.", "אָמְרוּן", "לוֹן.", "אָכְלוּן", "וְאַתּוֹן", "שָׁתֵיי.", "וְכֵיוָן", "דַּהֲוָה", "חַד", "מִינְּהוֹן", "שָׁרֵי", "זִיקָא", "וִיהַיב", "לֵיהּ", "גַּו", "פּוּמֵיהּ.", "הֲוָה", "רוּחָא", "נְפַק", "וַהֲוָה", "חֲנַק", "לֵיהּ.", "הָדָא", "הוּא", "דִכְתִיב", "מַשָּׂא", "בַּעְרָב.", "מְטוּל", "רַב", "בַּעֲרָבִיָיא.", "בַּיַּעַר", "בַּעְרַב", "תָּלִינוּ.", "מִי", "נְתוּנִים", "בְּיַעַר", "הַלְּבָנוֹן", "בַּעְרַב", "תָּלִינוּ.", "אֶלָּא", "אוֹרְחוֹת", "דְּדָנִים.", "כֵּן", "אוֹרַחְהוֹן", "דִּבְנֵי", "דוֹדַיָיא", "עָבְדִין.", "יִשְׁמָעֵאל", "שֶׁצָּמָא", "לֹא", "לִקְרַאת", "צָמֵא", "הֵתָיוּ", "מָיִם.", "וַיִּפְקַח", "אֱלֹהִים", "אֶת", "עֵינֶיהָ", "וַתֵּרֶא", "בְּאֵר", "מָיִם.", "לָא", "מִן", "טֵיבוּתְכוֹן", "אָתוּן", "לְגַבֵּיכוֹן.", "כִּי", "מִפְּנֵי", "חֲרָבוֹת", "נָדָדוּ", "מִפְּנֵי", "חֶרֶב", "נְטוּשִׁה.", "שֶׁלֹּא", "רָצוּ", "לְשַׁמֵּר", "אֶת", "שְׁמִיטֵּיהֶם.", "כְּמַה", "דְאַתְּ", "אָמַר", "וְהַשְּׁבִיעִית", "תִּשְׁמְטֶנָּה", "וּנְטַשְׁתָּהּ.", "וּמִפְּנֵי", "קֶשֶׁת", "דְּרוּכָה.", "שֶׁלֹּא", "רָצוּ", "לְשַׁמֵּר", "שַׁבְּתוֹתֵיהֶם.", "כְּמַה", "דְאַתְּ", "אָמַר", "בַּיָּמִים", "הָהֵמָּה", "רָאִיתִי", "בִיהוּדָה", "דֹורְכִים", "גִּיתּוֹת", "בַּשַּׁבָּת.", "וּמִפְּנֵי", "כּוֹבֶד", "מִלְחָמָה.", "שֶׁלֹּא", "רָצוּ", "לְהִלָּחֵם", "בְּמִלְחַמְתָּהּ", "שֶׁלְתּוֹרָה.", "[כְּמַה", "דְאַתְּ", "אָמַר]", "עַל", "כֵּן", "יֵאָמַר", "בְּסֵפֶר", "מִלְחֲמוֹת", "יי."]

abbrev priests (thousands : Nat) : Nat := thousands * 1000
abbrev suffocated (ateSalted openedSkin : Bool) : Bool := ateSalted && openedSkin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["אָמַר", "רִבִּי", "יוֹחָנָן.", "שְׁמוֹנִים"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 10).take 3 = ["חַיָילוֹתָיו", "שֶׁלְנְבוּכַד", "נֶצַר."]) else
  false


def participant (p : Person) : Bool :=
  if p = «ishmael» then decide ((words.drop 76).take 2 = ["יִשְׁמָעֵאל", "שֶׁצָּמָא"]) else
  if p = «hagar» then decide ((words.drop 83).take 4 = ["וַיִּפְקַח", "אֱלֹהִים", "אֶת", "עֵינֶיהָ"]) else
  if p = «isaiah» then decide ((words.drop 54).take 2 = ["מַשָּׂא", "בַּעְרָב."]) else
  if p = «nehemiah» then decide ((words.drop 123).take 4 = ["בַּיָּמִים", "הָהֵמָּה", "רָאִיתִי", "בִיהוּדָה"]) else
  false

theorem textualCase (t : Nat) :
    (participant «ishmael» = true ∧
     participant «hagar» = true ∧
     participant «isaiah» = true ∧
     participant «nehemiah» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 3).take 4 = ["שְׁמוֹנִים", "אֶלֶף", "פִּירְחֵי", "כְהוּנָּה"]) ∧
    (t = 80 → priests t = 80000)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold priests
  omega

theorem consequence (a o : Bool) :
    (participant «ishmael» = true ∧
     participant «hagar» = true ∧
     participant «isaiah» = true ∧
     participant «nehemiah» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 24).take 6 = ["הֵבִיאוּ", "לִפְנֵיהֶן", "מִינֵי", "מְלוחִים", "וְנוֹדוֹת", "נְפוּחוֹת."]) ∧
    (suffocated a o = true ↔ a = true ∧ o = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

end Talmud.EightyThousandYoungPriestsFled
