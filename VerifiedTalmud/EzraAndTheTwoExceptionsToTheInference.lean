import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 1:6:9. Track the dependency of the argument from bathing on both local practice and the historical enactment. Changing only the date relative to Ezra’s enactment can affect the inference only where the practice is observed. Even restricting attention to cases in which exactly one of the two prerequisites fails, loss of the inference does not reveal whether the case predates the enactment. -/
namespace Talmud.EzraAndTheTwoExceptionsToTheInference
open Catalog

def words : List String := ["בְּתַשְׁמִישׁ", "הַמִּיטָּה.", "אִיתָא", "חֲמִי.", "בִּרְחִיצָה", "אָסוּר.", "בְּתַשְׁמִישׁ", "הַמִּיטָּה", "לֹא", "כָל", "שֶׁכֵּן.", "תִּיפְתָּר", "בְּמָקוֹם", "שֶׁאֵין", "טוֹבְלִין", "אוֹ", "קוֹדֶם", "עַד", "שֶׁלֹּא", "הִתְקִין", "עֶזְרָא", "טְבִילָה", "לְבַעֲלֵי", "קֶרִיִּין.", "רִבִּי", "יַעֲקֹב", "בַּר", "אַחָא", "רִבִּי", "אִימִּי", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "אֵין", "קֶרִי", "אֶלָּא", "מִתַּשְׁמִישׁ", "הַמִּיטָּה.", "רַב", "חוּנָה", "אָמַר.", "אֲפִילוּ", "רָאָה", "עַצְמוֹ", "נִיאוֹת", "בַּחֲלוֹם.", "הֲווֹן", "בָּעֵיי", "מֵימַר.", "וּבִלְבַד", "מֵאִשָּׁה.", "רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵה", "תְּרֵיהוֹן", "אָמְרִין.", "אֲפִילוּ", "מִדָּבָר", "אַחֵר.", "תַּמָּן", "תַנִּינָן.", "יוֹם", "הַכִּיפּוּרִים", "אָסוּר", "בַּאֲכִילָה", "וּבִשְׁתִיָיה", "וּבִרְחִיצָה", "וּבְסִיכָה", "וּבִנְעִילַת", "הַסַּנְדָּל", "וּבְתַשְׁמִישׁ", "הַמִּיטָּה.", "וְתַנֵּי", "עֲלָהּ.", "בַּעֲלֵי", "קֶרִיִּין", "טוֹבְלִין", "כְדַרְכָּן", "בְּצִינְעָה", "בְיוֹם", "הַכִּיפּוּרִים.", "לֵית", "הָדָא", "פְלִיגָא", "עַל", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "פָּתַר", "לָהּ", "בְּמִי", "שֶׁשִּׁימֵּשּׁ", "מִיטָּתוֹ", "מִבְּעוֹד", "יוֹם", "וְשָׁכַח", "וְלֹא", "טָבַל.", "וְהָא", "תַנֵּי.", "מַעֲשֶׂה", "בְּירִבִּי", "יוֹסִי", "בֶּן", "חֲלַפְתָּא", "שֶׁרָאוּ", "טוֹבֵל", "אוֹתוֹ", "בְּצִינְעָה", "בְיוֹם", "הַכִּיפּוּרִים.", "אִית", "לָךְ", "מֵימַר", "עַל", "אוֹתוֹ", "הַגּוּף", "הַקָּדוֹשׁ", "בְּשׁוֹכֵחַ."]

def inference (custom enacted : Bool) := custom && enacted

def inPassage (p : Person) : Bool :=
  if p = «ezra» then decide ((words.drop 20).take 1 = ["עֶזְרָא"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 24).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אַחָא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 31).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 28).take 2 = ["רִבִּי", "אִימִּי"]) else
  if p = «rav-huna» then decide ((words.drop 40).take 2 = ["רַב", "חוּנָה"]) else
  if p = «rabbi-yonah» then decide ((words.drop 53).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 55).take 2 = ["וְרִבִּי", "יוֹסֵה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 105).take 4 = ["בְּירִבִּי", "יוֹסִי", "בֶּן", "חֲלַפְתָּא"]) else
  false

theorem textualCase (c : Bool) :
    (participant «rabbi-ammi» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    ((inPassage «ezra» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 4).take 2 = ["בִּרְחִיצָה", "אָסוּר."] ∧
     (words.drop 11).take 13 = ["תִּיפְתָּר", "בְּמָקוֹם", "שֶׁאֵין", "טוֹבְלִין", "אוֹ", "קוֹדֶם", "עַד", "שֶׁלֹּא", "הִתְקִין", "עֶזְרָא", "טְבִילָה", "לְבַעֲלֵי", "קֶרִיִּין."]) ∧
    (inference c true ≠ inference c false ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (participant «rabbi-ammi» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    ((inPassage «ezra» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 12).take 3 = ["בְּמָקוֹם", "שֶׁאֵין", "טוֹבְלִין"] ∧
     (words.drop 16).take 8 = ["קוֹדֶם", "עַד", "שֶׁלֹּא", "הִתְקִין", "עֶזְרָא", "טְבִילָה", "לְבַעֲלֵי", "קֶרִיִּין."]) ∧
    (¬ ∃ f : Bool → Bool, ∀ t, f (inference (!t) t) = t)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.EzraAndTheTwoExceptionsToTheInference
