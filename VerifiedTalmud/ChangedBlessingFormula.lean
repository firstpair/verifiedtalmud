import VerifiedTalmud.Catalog
/-! 6:2:3–4. A true flag means the wording departs from the formula the sages coined. The ruling reported in Shmuel’s name follows Rabbi Meir. A true flag means the blessing is said over the leek, a false flag over the plums. This is the reasoning of Bar Kappara’s students. -/
namespace Talmud.ChangedBlessingFormula
open Catalog

def paragraph3 : List String := ["תַּנִּי", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "כָּל", "הַמְּשַׁנֶּה", "עַל", "הַמַּטְבֵּעַ", "שֶׁטָּבְעוּ", "חַכָמִים", "לֹא", "יָצָא", "יְדֵי", "חוֹבָתוֹ.", "רִבִּי", "יוּדָה", "אוֹמֵר", "כָּל", "שֶׁנִּשְׁתַּנֶּה", "מִבְּרִיָיתוֹ", "וְלֹא", "שִׁינָּה", "בִּרְכָתוֹ", "לֹא", "יָצָא.", "רִבִּי", "מֵאִיר", "אוֹמֵר", "אֲפִילוּ", "אָמַר", "בָּרוּךְ", "שֶׁבָּרָא", "הַחֵפֶץ", "הַזֶּה.", "מַה", "נָאֶה", "הוּא", "זֶה", "יָצָא.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְּשֵׁם", "שְׁמוּאֵל", "הֲלָכָה", "כְּרִבִּי", "מֵאִיר.", "מִילְתֵיהּ", "דְּרַב", "אָמְרָה", "כֵן.", "חַד", "פַּרְסוֹי", "אָתָא", "לְגַבֵּי", "רַב", "בְּגִין", "דַּאֲנָא", "אֲכַל", "פִּיסָּתִי", "וְלָא", "אֲנָא", "חֲכִים", "מְבָרְכָא", "עָלֵיהּ", "וַאֲנָא", "אֲמַר", "בָּרוּךְ", "דְּבָרָא", "הָדֵין", "פִּסָּא", "נְפִיק", "אֲנָא", "יְדֵי", "חוֹבָתִי.", "אֲמַר", "לֵיהּ", "אִין."]
def paragraph4 : List String := ["רַב", "יְהוּדָה", "בְשֵׁם", "אַבָּא", "בַּר", "בַּר", "חָנָה", "בַּר", "קַפָּרָא", "וּתְרֵין", "תַּלְמִידוֹי", "נִתְאָרְחוּ", "אֵצֶל", "בַּעַל", "הַבַּיִת", "בְּהָדֵין", "פּוּנְדָקָא", "דְּבִרְכָתָא", "אַפִּיק", "קוֹמֵיהוֹן", "פְּרָגִן", "וְאַחְוָנִיָיא", "וְקֵפַלוֹטִין.", "אָמְרֵי", "נְבָרֵךְ", "עַל", "קֵפַלוֹטָה", "דּוּ", "פָטַר", "אַחְוָנִיתָא", "וְלֹא", "פָטַר", "פְּרָגִיתָא.", "נְבָרֵךְ", "עַל", "אַחְוָנִיָיתָא", "לָא", "פָטַר", "לָא", "דֵין", "וְלָא", "דֵין.", "קָפַץ", "חַד", "וּבֵירַךְ", "עַל", "פְּרָגִיתָא", "שֶׁהַכֹּל", "נִהְיֶה", "בִּדְבָרוֹ.", "גָּחִיךְ", "לֵיהּ", "חַבְרֵיהּ.", "אָמַר", "לֵיהּ", "בַּר", "קַפָּרָא", "לֹא", "לְזֶה", "גוֹרְגְּרָן", "אֶלָּא", "לָךְ", "לוֹגְלְגָן.", "זֶה", "עָשָׂה", "בְּגַרְגְּרָנוּתוֹ", "אַתָּה", "לָמָּה", "לִגְלַגְתָּה.", "וְלָזֶה", "אָמַר", "חָכָם", "אֵין", "כַּאן", "זָקֵן", "אֵין", "כַּאן.", "אָמְרוּ", "לֹא", "יָצְאָה", "שְׁנָתָן", "עַד", "שֶׁמֵּתוּ.", "אָמַר", "רִבִּי", "יוֹסֵי", "הָא", "אָזְלִינָן", "תְּרֵין", "וְלֹא", "שְׁמָעִינָן", "מִינָהּ", "כְּלוּם.", "מַיי", "כְדֵין", "מִסְתַּבְּרָא", "מְבָרֵךְ", "עַל", "הַקֶּפַלוֹט", "שֶׁהַכֹּל", "נִהְיֶה", "בִּדְבָרוֹ", "טְפֵילָה", "לְיֶרֶק", "."]

def words : List String := paragraph3 ++ paragraph4
abbrev yoseValid (changed : Bool) := !changed
abbrev meirValid (_changed : Bool) := true
abbrev leftUncovered (onLeek : Bool) : Nat := if onLeek then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 3 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 1 = ["יוּדָה"]) else
  if p = «rabbi-meir» then decide ((words.drop 26).take 1 = ["מֵאִיר"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 40).take 3 = ["יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 44).take 1 = ["שְׁמוּאֵל"]) else
  if p = «rav» then decide ((words.drop 49).take 1 = ["דְּרַב"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 79).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «bar-kappara» then decide ((words.drop 86).take 2 = ["בַּר", "קַפָּרָא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 4).take 10 = ["כָּל", "הַמְּשַׁנֶּה", "עַל", "הַמַּטְבֵּעַ", "שֶׁטָּבְעוּ", "חַכָמִים", "לֹא", "יָצָא", "יְדֵי", "חוֹבָתוֹ."] ∧
     (words.drop 30).take 4 = ["בָּרוּךְ", "שֶׁבָּרָא", "הַחֵפֶץ", "הַזֶּה."]) ∧
    (yoseValid c ≠ meirValid c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 106).take 6 = ["דּוּ", "פָטַר", "אַחְוָנִיתָא", "וְלֹא", "פָטַר", "פְּרָגִיתָא."] ∧
     (words.drop 115).take 6 = ["לָא", "פָטַר", "לָא", "דֵין", "וְלָא", "דֵין."]) ∧
    (leftUncovered l = 1 ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ChangedBlessingFormula
