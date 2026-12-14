import VerifiedTalmud.Catalog
/-! 4:5:5–6. The second flag is the decree he mentions, under which they were sent back. Only fruit picked for that purpose from the first may be brought as liquid; acquisition by the owner changes nothing. Rabbi Lazar is taken as Rabbi Elazar ben Pedat. -/
namespace Talmud.AlexandrianHallahAndEarlyFirstFruits
open Catalog

def paragraph5 : List String := ["אַנְשֵׁי", "אֲלֶכְסַנְדְּרִיאָה", "הֵבִיאוּ", "חַלּוֹתֵיהֶן", "מֵאֲלֶכְסַנְדְּרִיאָה", "וְלֹא", "קִיבְּלוּ", "מֵהֶן.", "אָמַר", "רִבִּי", "בָּא", "מָרִי", "וְלֹא", "רִבִּי", "חִיָיה", "רוֹבָא", "הִיא", "עוֹד", "הוּא", "אִית", "לֵיהּ", "וְגָזְרוּ", "עֲלֵיהֶן", "וְהֶחֱזִירוּם."]
def paragraph6 : List String := ["אַנְשֵׁי", "הַר", "צְבוֹעִים", "הֵבִיאוּ", "בִּיכּוּרֵיהֶם", "קוֹדֶם", "לָעֲצֶרֶת", "וְלֹא", "קִיבְּלוּ", "מֵהֶן.", "תַּנִּינָן", "תַּמָּן", "אֵין", "מְבִיאִין", "בִּכּוּרִים", "מַשְׁקִין.", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "לָעְזָר", "כֵּינִי", "מַתְנִיתָא", "אֵין", "עוֹשִין", "בִּכּוּרִים", "מַשְׁקִין", "אֲפִילוּ", "מִשֶׁזָּכוּ", "בָהֶן", "בְּעָלִים.", "וְהָתַנֵּי", "דָּרַךְ", "בִּיכּוּרִים", "מַשְׁקֶה", "לַהֲבִיאָן", "מְנַיִין", "שֶׁיָּבִיא", "תַּלְמוּד", "לוֹמַר", "תָּבִיא.", "תִּיפְתָּר", "שֶׁלְּקָטָן", "מִשָּׁעָה", "הָרִאשׁוֹנָה", "עַל", "מְנָת", "כֵּן.", "וְכָאן", "לֹא", "לְקָטָן", "מִשָּׁעָה", "רִאשׁוֹנָה", "עַל", "מְנָת", "כֵּן."]

def words : List String := paragraph5 ++ paragraph6
abbrev received (fromAbroad decreeApplied : Bool) := !(fromAbroad && decreeApplied)
abbrev mayPress (pickedForThat ownerAcquired : Bool) := pickedForThat

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-mari» then decide ((words.drop 9).take 3 = ["רִבִּי", "בָּא", "מָרִי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 13).take 3 = ["רִבִּי", "חִיָיה", "רוֹבָא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 40).take 2 = ["רִבִּי", "הִילָא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 43).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-abba-mari» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 7 = ["וְלֹא", "קִיבְּלוּ", "מֵהֶן.", "אָמַר", "רִבִּי", "בָּא", "מָרִי"]) ∧
    (received true d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (o : Bool) :
    (inPassage «rebbi-abba-mari» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 47).take 8 = ["אֵין", "עוֹשִין", "בִּכּוּרִים", "מַשְׁקִין", "אֲפִילוּ", "מִשֶׁזָּכוּ", "בָהֶן", "בְּעָלִים."]) ∧
    (mayPress false o = false ∧ mayPress true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AlexandrianHallahAndEarlyFirstFruits
