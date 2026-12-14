import VerifiedTalmud.Catalog
/-! 2:4:1–2. The first flag marks a victim permitted to enter. The second marks an optional act, as Abba Shaul requires by comparison with chopping wood. The first flag marks a blow behind him and the second an upward stroke. Rabbi Yannai, by contrast, exiles him for every stroke. -/
namespace Talmud.ButcherStrokeAndExile
open Catalog

def paragraph1 : List String := ["משנה:", "זָרַק", "אֶת", "הָאֶבֶן", "לַחֲצֵירוֹ", "וְהָרַג", "אִם", "יֵשׁ", "רְשׁוּת", "לַנִּיזָּק", "לִיכָּנֵס", "לְשָׁם", "גּוֹלֶה.", "וְאִם", "לָאו", "אֵינוֹ", "גוֹלֶה.", "שֶׁנֶּאֱמַר", "וַאֲשֶׁר", "יָבֹא", "אֶת", "רֵעֵהוּ", "בַיַּעַר.", "מָה", "הַיַּעַר", "רְשׁוּת", "לַנִּיזָּק", "וְלַמַּזִּיק", "לִיכָּנֵס", "לְשָׁם.", "יָצָא", "חֲצַר", "בַּעַל", "הַבַּיִת", "שֶׁאֵין", "רְשׁוּת", "לַנִּיזָּק", "וְלַמַּזִּיק", "לִיכָּנֵס", "לְשָׁם.", "אַבָּא", "שָׁאוּל", "אוֹמֵר", "מַה", "חֲטָבַת", "עֵצִים", "רְשׁוּת.", "יָצָא", "הָאָב", "הַמַּכֶּה", "אֶת", "בְּנוֹ", "וְהָרַב", "הָרוֹדֶה", "אֶת", "תַּלְמִידוֹ", "וּשְׁלִיחַ", "בֵּית", "דִּין:"]
def paragraph2 : List String := ["הלכה:", "זָרַק", "אֶת", "הָאֶבֶן", "לַחֲבירוֹ", "כול׳.", "אָמַר", "רִבִּי", "יַנַּאיִ", "טַבָּח", "שֶׁהוּא", "מְקַצֵּב", "וְהִיכָּה", "בֵּין", "מִלְּמַעֲלָה", "בֵין", "מִלְּמַטָּה", "גּוֹלֶה.", "וְאַתְיָיא", "כַּיי", "דָּמַר", "רִבִּי", "הוּנָא.", "טַבָּח", "שֶׁהוּא", "מְקַצֵּב", "וְהִכָּה", "לְפָנָיו", "לְמַטָּן", "גּוּלֶה", "לְמַעֲלָן", "אֵינוֹ", "גוֹלֶה.", "לְאַחֲרָיו", "לְמַעֲלָן", "גּוֹלֶה", "לְמַטָּן", "אֵינוֹ", "גוֹלֶה.", "אָמַר", "רִבִּי", "יִצְחָק.", "כָּל", "מִילָּה", "וּמִילָּה", "לְדַעְתֵּיהּ.", "יָשַׁב", "לוֹ", "עַל", "גַּבֵּי", "מִיטָּה", "בַיּוֹם", "וְאֵין", "דֶּרֶךְ", "הַתִּינּוֹק", "לִינָּתֵן", "עַל", "גַּבֵּי", "מִיטָּה", "בַיּוֹם", "גּוֹלֶה.", "בַּלַּיְלָה", "וְדֶרֶךְ", "הַתִּינּוֹק", "הַנָּתוּן", "עַל", "גַּבֵּי", "מִיטָּה", "בַּלַּיְלָה", "אֵינוֹ", "גּוֹלֶה.", "יָשַׁב", "לֹו", "עַל", "גַּבֵּי", "עֲרִיסָה", "בַיּוֹם", "וְדֶרֶךְ", "הַתִּינּוֹק", "לִינָּתֵן", "עַל", "גַּבֵּי", "עֲרִיסָה", "בַיּוֹם", "אֵינוֹ", "גּוֹלֶה.", "בַּלַּיְלָה", "וְאֵין", "דֶּרֶךְ", "הַתִּינּוֹק", "לִינָּתֵן", "עַל", "גַּבֵּי", "עֲרִיסָה", "בַלַּיְלָה", "גּוֹלֶה."]

def words : List String := paragraph1 ++ paragraph2
abbrev exiled (victimMayEnter optionalAct : Bool) := victimMayEnter && optionalAct
abbrev hunaExiled (behind upward : Bool) := behind == upward

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 40).take 2 = ["אַבָּא", "שָׁאוּל"]) else
  if p = «rabbi-yannai» then decide ((words.drop 66).take 2 = ["רִבִּי", "יַנַּאיִ"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 6).take 7 = ["אִם", "יֵשׁ", "רְשׁוּת", "לַנִּיזָּק", "לִיכָּנֵס", "לְשָׁם", "גּוֹלֶה."]) ∧
    (exiled v true = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «abba-shaul» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 86).take 12 = ["לְפָנָיו", "לְמַטָּן", "גּוּלֶה", "לְמַעֲלָן", "אֵינוֹ", "גוֹלֶה.", "לְאַחֲרָיו", "לְמַעֲלָן", "גּוֹלֶה", "לְמַטָּן", "אֵינוֹ", "גוֹלֶה."]) ∧
    (hunaExiled false false = true ∧ hunaExiled false true = false ∧ hunaExiled true true = true ∧ hunaExiled true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ButcherStrokeAndExile
