import VerifiedTalmud.Catalog
/-! 4:1:4. Rabbi Naftali’s local familiarity and Rav Huna’s festival case are compatible. Given local recognition, only the arrival of unfamiliar visitors defeats recognition by the whole audience. Under an audience-wide recognition test, changing the visitors’ knowledge changes the result precisely when visitors are present and the locals already recognize the priest. -/
namespace Talmud.FamiliarityAndTheFestivalCrowd
open Catalog

def words : List String := ["וְהָא", "תַנֵּי.", "אִם", "הָיָה", "דָשׁ", "בְּעִירוֹ", "מוּתָּר.", "כְּהָדָא", "רִבִּי", "נַפְתָּלִי", "הַוָות", "אֶצְבַּעָתֶיהּ", "עֲקוּמָה.", "אֲתַא", "שְׁאַל", "לְרִבִּי", "מָנָא.", "אָמַר", "לֵיהּ.", "מִכֵּיוָן", "שֶׁאַתָּה", "דָשׁ", "בְּעִירָךְ", "מוּתָּר.", "רַב", "חוּנָה", "מְעַבֵּר", "זַלְדָּקָן.", "וְהָא", "תַנֵּי.", "אִם", "הָיָה", "דָשׁ", "בְּעִירוֹ", "מוּתָּר.", "אָמַר", "רִבִּי", "מָנָא.", "רִיגְלָא", "הַוָות.", "בְּגִין", "שֶׁלֹּא", "יְהוּ", "אוֹמְרִין.", "רָאִינוּ", "קָטָן", "נוֹשֵׂא", "אֶת", "כַּפָּיו.", "אָמַר", "רִבִּי", "יוֹסֵה.", "זֹאת", "אוֹמֶרֶת", "שֶׁאָסוּר", "לְהִסְתַּכֵּל", "בַּכֹּהֲנִים", "בַּשָּׁעָה", "שֶׁהֵן", "מְבָרְכִין.", "אָמַר", "רִבִּי", "חַגַּיי.", "כְּלוּם", "אָמְרוּ.", "אֵין", "מִסְתַּכְּלִין.", "לָא", "מִפְּנֵי", "הֶסִּיעַ", "דַּעַת.", "מֹשֶׁה.", "דַּאֲנָא", "מִסְתַּכַּלְנָא", "וְלָא", "מְסַעָה", "דַּעְתִּי."]

def familiarToAll (residents visitors knowVisitors : Bool) := residents && (!visitors || knowVisitors)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-naftali» then decide ((words.drop 8).take 2 = ["רִבִּי", "נַפְתָּלִי"]) else
  if p = «rav-huna» then decide ((words.drop 24).take 2 = ["רַב", "חוּנָה"]) else
  false

theorem textualCase (v k : Bool) :
    (inPassage «rebbi-naftali» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 19).take 5 = ["מִכֵּיוָן", "שֶׁאַתָּה", "דָשׁ", "בְּעִירָךְ", "מוּתָּר."] ∧
     (words.drop 38).take 2 = ["רִיגְלָא", "הַוָות."]) ∧
    (familiarToAll true v k = false ↔ v = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases k <;> decide

theorem consequence (l v : Bool) :
    (inPassage «rebbi-naftali» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 2).take 5 = ["אִם", "הָיָה", "דָשׁ", "בְּעִירוֹ", "מוּתָּר."] ∧
     (words.drop 44).take 5 = ["רָאִינוּ", "קָטָן", "נוֹשֵׂא", "אֶת", "כַּפָּיו."]) ∧
    (familiarToAll l v false ≠ familiarToAll l v true ↔ l = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases v <;> decide

end Talmud.FamiliarityAndTheFestivalCrowd
