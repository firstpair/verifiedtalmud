import VerifiedTalmud.Catalog
/-! 4:1:4. In the three reports about Rabbi Shmuel bar Rav Yitzḥak, correcting the posture of an interpreter suffices only if the mediator is present and the interpretation is oral. If reading the interpretation from the book is the only defect, switching to oral delivery suffices. The converse identifies the two other conditions from the effect of that change. -/
namespace Talmud.ShmuelAndTheInterpreterAtThePillar
open Catalog

def words : List String := ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "עָאַל", "לַכְּנִישְׁתָּא.", "חַד", "בַּר", "נַשׁ", "קָאִים", "מְתַרְגֵּם", "סְמִיךְ", "לָעֲמוּדָא.", "אֲמַר", "לֵיהּ.", "אָסוּר", "לָךְ.", "כְּשֵׁם", "שֶׁנִּיתְנָה", "בְּאֵימָה", "וְיִרְאָה", "כָּךְ", "אָנוּ", "צְרִיכִין", "לִנְהוֹג", "בָּהּ", "בְּאֵימָה", "וְיִרְאָה.", "רִבִּי", "חַגַּי", "אָמַר.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "עָאַל", "לַכְּנִישְׁתָּא.", "חֲמָא", "חוּנָה", "קָאִים", "מְתַרְגֵּם", "וְלָא", "מֵקִים", "בַּר", "נַשׁ", "תַּחְתּוֹי.", "אֲמַר", "לֵיהּ.", "אֲסִיר", "לָךְ.", "כְּשֵׁם", "שֶׁנִּיתְנָה", "עַל", "יְדֵי", "סִרְסוּר", "כָּךְ", "אָנוּ", "צְרִיכִין", "לִנְהוֹג", "בָּהּ", "עַל", "יְדֵי", "סִרְסוּר.", "עָאַל", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "וְעָבְדָהּ", "שְׁאֵילָה.", "אָנֹכִי", "עוֹמֵד", "בֵּין", "יְי", "וּבֵינֵיכֶם", "בָּעֵת", "הַהִיא", "לְהַגִּיד", "לָכֶם", "אֶת", "דְּבַר", "יְי.", "רִבִּי", "חַגַּיי", "אָמַר.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "עָאַל", "לַכְּנִישְׁתָּא.", "חֲמָא", "חַד", "סְפַר", "מוֹשִׁט", "תַּרְגוּמָא", "מִן", "גַּו", "סִיפְרָא.", "אֲמַר", "לֵיהּ.", "אֲסִיר", "לָךְ.", "דְּבָרִים", "שֶׁנֶּאֶמְרוּ", "בַפֶּה", "בַפֶּה", "וּדְבָרִים", "שֶׁנֶּאֶמְרוּ", "בִכִתָב", "בִּכְתָב."]

def conforms (leaning mediator reading : Bool) := !leaning && mediator && !reading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 0).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  if p = «rabbi-haggai» then decide ((words.drop 84).take 2 = ["רִבִּי", "חַגַּיי"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 66).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  false

theorem textualCase (m r : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 10).take 4 = ["קָאִים", "מְתַרְגֵּם", "סְמִיךְ", "לָעֲמוּדָא."] ∧
     (words.drop 18).take 4 = ["כְּשֵׁם", "שֶׁנִּיתְנָה", "בְּאֵימָה", "וְיִרְאָה"] ∧
     (words.drop 54).take 3 = ["עַל", "יְדֵי", "סִרְסוּר"]) ∧
    (conforms true m r ≠ conforms false m r ↔ m = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

theorem consequence (l m : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 94).take 8 = ["חֲמָא", "חַד", "סְפַר", "מוֹשִׁט", "תַּרְגוּמָא", "מִן", "גַּו", "סִיפְרָא."] ∧
     (words.drop 106).take 8 = ["דְּבָרִים", "שֶׁנֶּאֶמְרוּ", "בַפֶּה", "בַפֶּה", "וּדְבָרִים", "שֶׁנֶּאֶמְרוּ", "בִכִתָב", "בִּכְתָב."]) ∧
    (conforms l m false ≠ conforms l m true ↔ l = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases m <;> decide

end Talmud.ShmuelAndTheInterpreterAtThePillar
