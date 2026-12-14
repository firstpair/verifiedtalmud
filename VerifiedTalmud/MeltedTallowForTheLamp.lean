import VerifiedTalmud.Catalog
/-! 2:1:21. The questioner argues that melted tallow needs no oil and unmelted tallow is not helped by it. The second flag is whether oil was added. -/
namespace Talmud.MeltedTallowForTheLamp
open Catalog

def words : List String := ["וְלֹא", "בְחֵלֶב.", "רַב", "בְּרוֹנָא", "אָמַר.", "חֵלֶב", "מַטִּיף", "לְתוֹכוֹ", "שֶׁמֶן", "כָּל", "שֶׁהוּא", "וּמַדְלִיק.", "יוֹסֵי", "בָעֵי.", "מָה", "אֲנָן", "קַיָימִין.", "אִם", "בְּמָחוּי.", "אֲפִילוּ", "לֹא", "נָתַן", "לְתוֹכוֹ", "שֶׁמֶן.", "וְתַנֵּי", "שְׁמוּאֵל.", "כָּל", "שֶׁמַּתִּיכִין", "אוֹתוֹ", "וְאֵינוֹ", "קָרוּשׁ", "מָחוּי", "הוּא.", "וְאִם", "בְּשֶׁאֵינוֹ", "מָחוּי.", "אֲפִילוּ", "נָתַן", "לְתוֹכוֹ", "שֶׁמֶן.", "אָתָא", "רַב", "חֲנַנְיָה", "רַב", "בְּרוֹנָא", "בְשֵׁם", "רַב.", "חֵלֶב", "מְהוּתָּךְ", "וְקִירְבֵי", "דָגִים", "מַדְלִיקִין", "בָּהֶן.", "רִבִּי", "חִיָיה", "בַּר", "אַשִּׁי", "עֲנִי", "מֵיתֵיה", "קוֹמֵי", "רַב.", "אֲמַר", "לֵיהּ.", "הֵן", "הֲוִיתָה.", "אֲמַר", "לֵיהּ.", "בְּעִיי", "מְשַׁח", "דְּזֵית.", "אֲמַר", "לֵיהּ.", "וְלָא", "הֲוָה", "לָךְ", "קִירִבֵי", "דָגְים."]

abbrev lights (melted oilAdded : Bool) := melted

def inPassage (p : Person) : Bool :=
  if p = «rav-berona» then decide ((words.drop 2).take 3 = ["רַב", "בְּרוֹנָא", "אָמַר."]) else
  if p = «shmuel-(amora)» then decide ((words.drop 25).take 1 = ["שְׁמוּאֵל."]) else
  if p = «rav» then decide ((words.drop 45).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 54).take 3 = ["חִיָיה", "בַּר", "אַשִּׁי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-berona» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 5).take 7 = ["חֵלֶב", "מַטִּיף", "לְתוֹכוֹ", "שֶׁמֶן", "כָּל", "שֶׁהוּא", "וּמַדְלִיק."]) ∧
    (lights m true = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-berona» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 47).take 6 = ["חֵלֶב", "מְהוּתָּךְ", "וְקִירְבֵי", "דָגִים", "מַדְלִיקִין", "בָּהֶן."]) ∧
    (lights true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.MeltedTallowForTheLamp
