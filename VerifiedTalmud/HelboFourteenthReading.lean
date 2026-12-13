import VerifiedTalmud.Catalog
/-! 2:3:3. If the universal fourteenth-day reading reported in Rabbi Ḥiyya’s name counts for the reader’s obligation, the lack-of-obligation objection disappears for both directions. No other condition is decided. The proposed common date changes the objection precisely for an otherwise unbound reader acting for an obligated recipient. -/
namespace Talmud.HelboFourteenthReading
open Catalog

def words : List String := ["בֶּן", "עִיר", "מָהוּ", "שֶׁיּוֹצִיא", "בֶּן", "כַּרַךְ", "יְדֵי", "חוֹבָתוֹ.", "יָיבֹא", "כְהָדָא.", "כֹּל", "שֶׁאֵינוֹ", "חַיָיב", "בַּדָּבָר", "אֵינוֹ", "מוֹצִיא", "אֶת", "הָרַבִּים", "יְדֵי", "חוֹבָתָן.", "בֶּן", "כַּרַךְ", "מָהוּ", "שֶׁיּוֹצִיא", "אֶת", "בֶּן", "עִיר", "יְדֵי", "חוֹבָתוֹ.", "יָיבֹא", "כְהָדָא.", "כֹּל", "שֶׁאֵינוֹ", "חַיָיב", "בַּדָּבָר", "אֵינוֹ", "מוֹצִיא", "אֶת", "הָרַבִּים", "יְדֵי", "חוֹבָתָן.", "אוֹ", "יָיבֹה", "כָהִיא", "דְאָמַר", "רִבִּי", "חֶלְבּוֹ", "רַב", "חוּנָה", "בְשֵׁם", "רִבּי", "חִיָיה", "רַבָּה.", "הַכֹּל", "יוֹצְאִין", "בְּאַרְבָּעָה", "עָשָׂר", "שֶׁהוּא", "זְמַן", "קְרִיאָתָהּ.", "רִבּי", "יוּדָן", "בָּעֵי.", "[בֶּן", "עִיר", "שֶׁ]נָּתַן", "דַּעְתּוֹ", "לַעֲקוֹר", "דִּירָתוֹ", "לֵילֵי", "חֲמִשָּׁה", "עָשָׂר.", "לֹא", "מַתְנִיתָא", "הִיא.", "בֶּן", "עִיר", "שֶׁהָלַךְ.", "לִכְרַךְ.", "מַתְנִיתָה", "בְּשֶׁהָיָה", "בַכַּרַךְ.", "מַה", "צְרִיכָה", "לֵיהּ.", "בְּשֶׁהָיָה", "בָעִיר.", "אֶבָל", "מַפְרִשֵׁי", "יָמִים", "וְהוֹלְכֵי", "מִדְבָּרוֹת", "קוֹרְאִין", "כְּדַרְכָן", "בְּאַרְבָּעָה", "עָשָׂר.", "אָמַר", "רִבִּי", "מָנָא.", "בְּעָתִיד", "לַחֲזוֹר", "לִמְקוֹמוֹ.", "אָמַר", "רִבִּי", "פִינְחָס.", "עַל", "כֵּן", "הַיְּהוּדִים", "הַפְּרָזִים.", "פָּרוּז", "הָיָה", "בְאוֹתָהּ", "שָׁעָה."]

def blocked (reader recipient : Bool) := !reader && recipient
def common (fourteenth usual : Bool) := fourteenth || usual

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 45).take 2 = ["רִבִּי", "חֶלְבּוֹ"]) else
  if p = «rav-huna» then decide ((words.drop 47).take 2 = ["רַב", "חוּנָה"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 50).take 3 = ["רִבּי", "חִיָיה", "רַבָּה."]) else
  false

theorem textualCase (usual recipient : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 10).take 10 = ["כֹּל", "שֶׁאֵינוֹ", "חַיָיב", "בַּדָּבָר", "אֵינוֹ", "מוֹצִיא", "אֶת", "הָרַבִּים", "יְדֵי", "חוֹבָתָן."] ∧
     (words.drop 53).take 7 = ["הַכֹּל", "יוֹצְאִין", "בְּאַרְבָּעָה", "עָשָׂר", "שֶׁהוּא", "זְמַן", "קְרִיאָתָהּ."]) ∧
    (blocked (common true usual) recipient = false) := by
  refine ⟨by decide, ?_⟩
  cases usual <;> cases recipient <;> decide

theorem consequence (day u r : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 20).take 9 = ["בֶּן", "כַּרַךְ", "מָהוּ", "שֶׁיּוֹצִיא", "אֶת", "בֶּן", "עִיר", "יְדֵי", "חוֹבָתוֹ."] ∧
     (words.drop 53).take 7 = ["הַכֹּל", "יוֹצְאִין", "בְּאַרְבָּעָה", "עָשָׂר", "שֶׁהוּא", "זְמַן", "קְרִיאָתָהּ."]) ∧
    (blocked (common day u) r ≠ blocked u r ↔ day = true ∧ u = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases day <;> cases u <;> cases r <;> decide

end Talmud.HelboFourteenthReading
