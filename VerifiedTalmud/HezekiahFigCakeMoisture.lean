import VerifiedTalmud.Catalog
/-! 3:3:3. In the mouth-moisture case, comparing Ḥizkiya’s restriction with Rabbi Yoḥanan’s general rule matters only when the moisture is unwanted and no prior preparation supplies an independent basis. The oven case remains outside both proposed replies only if the special fig-cake condition and prior preparation are both absent. -/
namespace Talmud.HezekiahFigCakeMoisture
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "הָיָה", "אוֹכֵל", "דְּבֵילָה", "בְּיָדַיִם", "מְסוֹאָבוֹת.", "הִכְנִיס", "יָדוֹ", "לְתוֹךְ", "פִּיו", "לִיטּוֹל", "אֶת", "הַצְּרוֹר.", "חִזְקִיָּה", "אָמַר.", "לֹא", "שָׁנוּ", "אֶלָּא", "דְבֵילָה", "שֶׁהוּא", "רוֹצֶה", "בַּמַּשְׁקִין", "שֶׁעַל", "אֶצְבָּעוֹ.", "הָא", "שְׁאָר", "כָּל", "הַדְּבָרִים", "לֹא.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "לֹא", "שַׁנְיָיא.", "הִיא", "דְבֵילָה", "הִיא", "שְׁאָר", "כָּל", "הַדְּבָרִים.", "מַתְנִיתָה", "פְלִיגָא", "עַל", "חִזְקִיָּה", "מַגַּע", "טְמֵא", "מֵת", "שֶׁהָיוּ", "אוֹכְלִין", "וּמַשְׁקִין", "לְתוֹךְ", "פִּיו.", "הִכְנִיס", "רֹאשׁוֹ", "לַאֲוִיר", "הַתַּנּוּר", "טָהוֹר", "וְטִימְּאֵהוּ.", "וְטָהוֹר", "שֶׁהָיוּ", "אוֹכְלִין", "וּמַשְׁקִין", "לְתוֹךְ", "פִּיו.", "הִכְנִיס", "רֹאשׁוֹ", "לַאֲוִיר", "הַתַּנּוּר", "טָמֵא", "וְנִיטְמָא.", "נִיחָא", "מַשְׁקִין", "טְמֵאִין.", "אוֹכְלִין", "מֵאֵיכָן", "הוּכְשְׁרוּ.", "לֹא", "מִמַּשְׁקֵה", "פִיו.", "תִּיפְתָּר", "אוֹ", "בִדְבֵילָה", "שְׁמֵינָה", "אוֹ", "בְאוֹכְלִין", "שֶׁהוּכְשְׁרוּ", "עַד", "שֶׁהֵן", "מִבַּחוּץ.", "מַתְנִיתָה", "פְלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן.", "אוֹכְלִין", "אוּכְלִין", "נְגוּבִין", "בְּיָדַיִם", "מְסוֹאָבוֹת", "בַּתְּרוּמָה", "אֲבָל", "לֹא", "בַּקּוֹדֶשׁ.", "פָּתַר", "לָהּ", "בַּזּוֹרֵק.", "אִם", "בַּזּוֹרֵק", "אֲפִילוּ", "בַקּוֹדֶשׁ.", "שֶׁמָּא", "יִשְׁכַּח", "וְיִגַּע.", "אִם", "שֶׁמָּא", "יִשְׁכַּח", "וְיִגַּע", "אֲפִילוּ", "בַתְּרוּמָה", "יְהֵא", "אָסוּר.", "מַאי", "כְדוֹן.", "אוֹכְלִי", "תְרוּמָה", "זְרִיזִין", "הֵן", "וִאֵינוֹ", "שׁוֹכֵחַ.", "אוֹכְלֵי", "הַקּוֹדֶשׁ", "אֵינָן", "זְרִיזִין", "וְהוּא", "שֹׁכֵח."]

def basis (desired previous : Bool) := desired || previous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((words.drop 14).take 2 = ["חִזְקִיָּה", "אָמַר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (d p : Bool) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 14 = ["לֹא", "שָׁנוּ", "אֶלָּא", "דְבֵילָה", "שֶׁהוּא", "רוֹצֶה", "בַּמַּשְׁקִין", "שֶׁעַל", "אֶצְבָּעוֹ.", "הָא", "שְׁאָר", "כָּל", "הַדְּבָרִים", "לֹא."] ∧
     (words.drop 30).take 11 = ["רִבִּי", "יוֹחָנָן", "אָמַר.", "לֹא", "שַׁנְיָיא.", "הִיא", "דְבֵילָה", "הִיא", "שְׁאָר", "כָּל", "הַדְּבָרִים."]) ∧
    (basis d p ≠ basis true p ↔ d = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

theorem consequence (f p : Bool) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 80).take 10 = ["תִּיפְתָּר", "אוֹ", "בִדְבֵילָה", "שְׁמֵינָה", "אוֹ", "בְאוֹכְלִין", "שֶׁהוּכְשְׁרוּ", "עַד", "שֶׁהֵן", "מִבַּחוּץ."]) ∧
    (basis f p = false ↔ f = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

end Talmud.HezekiahFigCakeMoisture
