import VerifiedTalmud.Catalog
/-! 2:6:9. The second flag puts him at a crossroads, where the word “refuge” was posted. The Rabbi Eliezer ben Yaakov who teaches this is not identified. The answers are numbered in order: wisdom, prophecy, and the Holy One. -/
namespace Talmud.SignpostsAndThreeAnswers
open Catalog

def words : List String := ["[נִגְמַר", "דִּינוֹ", "וּמֵת", "כֹּהֵן", "גָּדוֹל", "הֲרֵי", "זֶה", "אֵינוֹ", "גוֹלֶה.]", "תַּנֵּי", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר.", "מִקְלָט", "מִקְלָט", "כָתוּב", "בָּפָרָשַׁת", "דְּרָכִים.", "כְּדֵי", "שֶׁיְּהֵא", "הָרוֹצֵחַ", "רוֹאֶה", "אֶת", "הַכָּתוּב", "וְהוֹלֵךְ.", "אָמַר", "רִבִּי", "אָבוּן.", "כְּמִין", "יָד", "הָיְתָה", "מַרְאָה", "לָהֶן", "אֶת", "הַדֶּרֶךְ.", "אָמַר", "רִבִּי", "פִינְחָס.", "טוֹב", "וְיָשָׁר.", "לָמָּה", "הוּא", "טוֹב.", "שֶׁהוּא", "יָשָׁר.", "וְלָמָּה", "הוּא", "יָשָׁר.", "שֶׁהוּא", "טוֹב.", "עַל", "כֵּן", "יוֹרֶה", "חַטָּאִים", "בַּדָּרֶךְ.", "שֶׁמּוֹרֶה", "דֶּרֶךְ", "תְּשׁוּבָה.", "שָׁאֲלוּ", "לַחָכְמָה.", "חוֹטֵא", "מָהוּ", "עוֹנְשׁוֹ.", "אָמְרָה", "לָהֶם.", "חַטָּאִים", "תְּרַדֵּף", "רָעָה.", "שָׁאֲלוּ", "לַנְּבוּאָה.", "חוֹטֵא", "מָהוּ", "עוֹנְשׁוֹ.", "אָמְרָה", "לָהֶן.", "הַנֶּפֶשׁ", "הַחוֹטֵאת", "הִיא", "תָמוּת.", "שָׁאֲלו", "לְקוּדְשָׁא", "בְּרִיךְ", "הוּא.", "חוֹטֵא", "מָהוּ", "עוֹנְשׁוֹ.", "אָמַר", "לָהֶן.", "יַעֲשֶׂה", "תְשׁוּבָה", "וְיִתְכַּפֵּר", "לוֹ.", "הַיְינוֹ", "דִכְתִיב.", "עַל", "כֵּן", "יוֹרֶה", "חַטָּאִים", "בַּדָּרֶךְ.", "יוֹרֶה", "לַחַטָּאִים", "דֶּרֶךְ", "לַעֲשׂוֹת", "תְּשׁוּבָה.", "כְּתִיב", "כַּצִּפּוֹר", "לָנוּד", "כַּדְּרוֹר", "לָעוּף", "כֵּן", "אִישׁ", "נוֹדֵד", "מִמְּקוֹמוֹ."]

abbrev findsWay (signPosted atCrossroads : Bool) := signPosted || !atCrossroads
abbrev atoned (repents : Bool) (answer : Nat) := decide (answer = 3) && repents

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 27).take 3 = ["אָמַר", "רִבִּי", "אָבוּן."]) else
  if p = «rabbi-pinchas» then decide ((words.drop 37).take 3 = ["אָמַר", "רִבִּי", "פִינְחָס."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-pinchas» = true ∧
     (words.drop 15).take 4 = ["מִקְלָט", "מִקְלָט", "כָתוּב", "בָּפָרָשַׁת"]) ∧
    (findsWay s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-pinchas» = true ∧
     (words.drop 90).take 3 = ["יַעֲשֶׂה", "תְשׁוּבָה", "וְיִתְכַּפֵּר"]) ∧
    (atoned true 3 = true ∧ atoned true 1 = false ∧ atoned true 2 = false ∧ atoned false 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SignpostsAndThreeAnswers
