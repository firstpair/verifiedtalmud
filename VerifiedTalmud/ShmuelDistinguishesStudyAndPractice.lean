import VerifiedTalmud.Catalog
/-! 2:6:5. Shmuel’s opening distinction affirms the teaching as law for study while withholding practical instruction. It supplies a counterexample to the implication from study to practice within this report. When no practical ruling was given, the teaching might still be retained or rejected for study. An explicit affirmation of its status for study distinguishes Shmuel’s characterization. -/
namespace Talmud.ShmuelDistinguishesStudyAndPractice
open Catalog

def words : List String := ["שְׁמוּאֵל", "אָמַר", "כָּל", "הַהִיא", "הִילְכְתָא", "דְּרֵישֵׁיהּ", "דְּפִירְקָא", "אֲחָרִיָיא", "דְנִידָּה", "לַהֲלָכָה", "אֲבָל", "לֹא", "לְמַעֲשֶׂה.", "רִבִּי", "יַנַּיי", "עָרַק", "אֲפִילוּ", "מִתִּינּוֹקֶת", "שֶׁלֹּא", "הִגִּיעַ", "זְמַנָּהּ", "לִרְאוֹת", "וְנִישְׂאֵת.", "בָּעוּן", "קוֹמוֹי", "רִבִּי", "יוֹחָנָן", "מַהוּ", "לִבְעוֹל", "בְּעִילָה", "שְׁנִיָיה.", "אָמְרִין", "לִתְלוֹת", "בְּדַם", "הַמַּכָּה", "לֹא", "הוֹרֵי", "וְלִבְעוֹל", "בְּעִילָה", "שְׁנִיָיה", "הוּא", "מוֹרֵייא.", "מַה", "צְרִיכָה", "לָהּ", "בְּשֶׁבָּאוּ", "לֵיהּ", "יְמֵי", "הֶפְסֵק", "יְמֵי", "טָהֳרָה", "בֵּנְתַיִם.", "אָמַר", "רִבִּי", "אַבָּהוּ", "שׁוּשְׁבִּינֵיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא", "הֲוֵינָא", "שְׁאֵלִית", "לְרִבִּי", "אֶלְעָזָר", "מַהוּ", "לִבְעוֹל", "בְּעִילָה", "שְׁנִיָיה", "וְשָׁרָא", "לֵיהּ", "דְּהוּא", "סָבַר", "כַּהֲדָא", "דִשְׁמוּאֵל.", "דִּשְׁמוּאֵל", "אָמַר", "פִּירְצָה", "דְחוּקָה", "נִכְנָסִין", "בָּהּ", "בְּשַׁבָּת", "אֲפִילוּ", "מִשְׁרָת", "צְרוֹרוֹת.", "אָמַר", "רִבִּי", "חַגַּי", "שׁוּשְׁבִּינֵיהּ", "דְּרִבִּי", "שְׁמוּאֵל", "קַפּוֹדְקִיָּא", "הֲוֵינָא", "שְׁאֵילִית", "לְרִבִּי", "יֹאשִׁיָּה", "וְשָׁרַע", "מִינֵיהּ.", "שְׁאֵילִית", "לְרִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "אָמַר", "לִי", "מֵעַתָּה", "אֵי", "זֶה", "דַם", "נִידָּה", "וְאֵי", "זֶה", "דַם", "בְּתוּלִים.", "תַּנִּי", "כַּלָּה", "אֲסוּרָה", "לְבֵיתָהּ", "כָּל", "שִׁבְעָה", "וְאָסוּר", "לִיטוֹל", "מִמֶּנָּה", "כוֹס", "שֶׁל", "בְּרָכָה", "דִּבְרֵי", "רִבִּי", "אֱלִיעֶזֶר.", "מַאי", "טַעֲמָא", "דְּרִבִּי", "אֱלִיעֶזֶר", "אִי", "אֶיפְשַׁר", "שֶׁלֹּא", "יֵצֵא", "דַם", "נִידָּה", "עִם", "דַּם", "בְּתוּלִים."]

def admissible (asLaw asPractice : Bool) := asLaw && !asPractice

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שְׁמוּאֵל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (l p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["לַהֲלָכָה", "אֲבָל", "לֹא", "לְמַעֲשֶׂה."] ∧
     (words.drop 35).take 2 = ["לֹא", "הוֹרֵי"]) ∧
    (admissible l p = true ↔ ¬(l = true → p = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["לַהֲלָכָה", "אֲבָל", "לֹא", "לְמַעֲשֶׂה."] ∧
     (words.drop 23).take 4 = ["בָּעוּן", "קוֹמוֹי", "רִבִּי", "יוֹחָנָן"]) ∧
    ((admissible true p ≠ admissible false p) ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ShmuelDistinguishesStudyAndPractice
