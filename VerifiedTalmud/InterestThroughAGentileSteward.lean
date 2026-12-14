import VerifiedTalmud.Catalog
/-! 5:5:8–9. Rav illustrates lending within a family with himself and Rabba bar bar Ḥana; the baraita forbids a Jew to borrow at a shekel and lend at a sela. Flags: the lender and the borrower are Jews. The steward is treated as the lender: a Gentile steward may lend on interest, a Jewish one may not. -/
namespace Talmud.InterestThroughAGentileSteward
open Catalog

def paragraph8 : List String := ["לוֹוֶה", "אָדָם", "מִבָּנָיו", "וּבְנֹתָיו", "בְּרִיבִּית", "אֶלָּא", "שֶׁמְּחַנְּכָן", "בָּרִיבִּית.", "אָמַר", "רַב.", "כְּגוֹן", "אֲנָא", "לְרַבָּה", "בַּר", "בַּר", "חָנָה", "וְרַבָּה", "בַּר", "בַּר", "חָנָה", "לִי.", "לֹא", "יְהֵא", "אָדָם", "לוֹוֶה", "בְשֶׁקֶל", "וּמַלְוֶה", "בְסֶלַע.", "אֲבָל", "גּוֹי", "לוֹוֶה", "בְשֶׁקֶל", "וּמַלְוֶה", "בְסֶלַע."]
def paragraph9 : List String := ["יִשְׂרָאֵל", "לוֹוֶה", "מִגּוֹי", "וְגוֹי", "מִיִּשְׂרָאֵל", "וְיִשְׂרָאֵל", "נַעֲשֶׂה", "לוֹ", "עָרָב", "וְאֵינוֹ", "חוֹשֵׁשׁ", "מִשּׁוּם", "רִבִּית.", "יִשְׂרָאֵל", "שֶׁמִּינָה", "גוֹי", "אֶפִּיטְרוֹפָּא", "אוֹ", "סַנְטָר", "מוּתָּר", "לִלְווֹת", "מִמֶּנּוּ", "בְּרִיבִּית.", "וְגוֹי", "שֶׁמִּינָה", "יִשְׂרָאֵל", "אֶפִּיטְרוֹפָּא", "אוֹ", "סַנְטָר", "אָסוּר", "לִלְווֹת", "מִמֶּנּוּ", "בְּרִיבִּית.", "מָעוֹת", "גּוֹי", "שֶׁהָיוּ", "מוּפְקָדִין", "אֵצֶל", "יִשְׂרָאֵל", "אָסוּר", "לִלְווֹת", "בְּרִיבִּית.", "מָעוֹת", "יִשְׂרָאֵל", "שֶׁהָיוּ", "מוּפְקָדִין", "בְּיַד", "גּוֹי", "מוּתָּר", "לִלְווֹת", "מִמֶּנּוּ", "בְּרִיבִּית.", "זֶה", "הַכְּלָל.", "כָּל", "שֶׁהוּא", "בָּאַחֵרָיוּת", "יִשְׂרָאֵל", "אָסוּר.", "בָּאַחֵרָיוּת", "גּוֹי", "מוּתָּר."]

def words : List String := paragraph8 ++ paragraph9
abbrev interestOk (lenderJew borrowerJew : Bool) := !(lenderJew && borrowerJew)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 1 = ["רַב."]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 12).take 4 = ["לְרַבָּה", "בַּר", "בַּר", "חָנָה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 21).take 7 = ["לֹא", "יְהֵא", "אָדָם", "לוֹוֶה", "בְשֶׁקֶל", "וּמַלְוֶה", "בְסֶלַע."]) ∧
    (interestOk true b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 47).take 10 = ["יִשְׂרָאֵל", "שֶׁמִּינָה", "גוֹי", "אֶפִּיטְרוֹפָּא", "אוֹ", "סַנְטָר", "מוּתָּר", "לִלְווֹת", "מִמֶּנּוּ", "בְּרִיבִּית."]) ∧
    (interestOk false b = true ∧ interestOk true true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.InterestThroughAGentileSteward
