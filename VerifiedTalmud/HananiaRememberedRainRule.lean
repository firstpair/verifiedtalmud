import VerifiedTalmud.Catalog
/-! 1:2:4. The stated conditional rule for mentioning and requesting rain. Treat the later question about the Temple period separately. -/
namespace Talmud.HananiaRememberedRainRule
open Catalog

def words : List String := ["בְּעוֹן", "קוֹמוֹי.", "אוֹ", "נִימַר.", "כָּאן", "לְהַזְכִּיר", "כָּאן", "לַשְּׁאֵלָה.", "אֲמַר", "לוֹן.", "הֲלָכָה", "מָקוֹם", "שֶׁמַּזְכִּירִין", "שׁוֹאֲלִין.", "אָמַר", "רִבִּי", "יוֹסֵה", "לְרִבִּי", "חֲנַנְיָה", "אֲחוֹי", "דְּרַב", "הוֹשַׁעְיָה.", "נְהִיר", "אַתְּ", "כַּד", "הֲוִינָן", "קַיָימִין", "קוֹמֵי", "חָנוּתֵיהּ", "דְּרַב", "הוֹשַׁעְיָה", "חָבִיבָךְ.", "עָבַר", "רִבִּי", "זְעוּרָה", "וּשְׁאַלְנָן", "לֵיהּ", "וְאָמַר.", "עוֹד", "אֲנָא", "הִיא", "צְרִיכָה", "לִי.", "עָבַר", "רִבִּי", "יָסָא", "וּשְׁאַלְנָן", "לֵיהּ", "וְאָמַר.", "עוֹד", "אֲנָא", "הִיא", "צְרִיכָה", "לִי.", "וּבְסוֹפָהּ", "אַתְּ", "מְצַיֵית", "לֵיהּ", "וְאָמַר.", "לֹא", "שַׁנְיָיא.", "הֲלָכָה", "מָקוֹם", "שֶׁמַּזְכִּירִין", "שׁוֹאֲלִין.", "רִבִּי", "חִיָיה", "בַּר", "בָּא", "אֲתַא", "מִן", "צוֹר", "וְאָמַר", "מִן", "שְׁמֵיהּ", "דְּרִבִּי", "יוֹחָנָן.", "הֲלָכָה", "מָקוֹם", "שֶׁמַּזְכִּירִין", "שׁוֹאֲלִין.", "רִבִּי", "אָחָא", "דְרַשׁ", "בַּבֵית", "מִדְרָשְׁא.", "רִבִּי", "יִרְמְיָה", "דְרַשׁ", "בִּכְנִישְׁתָּא", "דְבוּלֵי.", "הֲלָכָה", "מָקוֹם", "שֶׁמַּזְכִּירִין", "שׁוֹאֲלִין.", "וְהָא", "תַנִּינָן.", "[בִּשְׁלשָׁה]", "בְּמַרְחֶשְׁוָן", "שׁוֹאֲלִין", "אֶת", "הַגְּשָׁמִים.", "אָמַר", "רִבִּי", "תַנְחוּם", "בַּר", "חִיָיה.", "בִּשְׁעַת", "הַמִּקְדַּשׁ", "שַׁנֵי."]

def conforms (mention request : Bool) := !mention || request

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hanania-the-brother-of-rav-hoshaia» then decide ((words.drop 17).take 5 = ["לְרִבִּי", "חֲנַנְיָה", "אֲחוֹי", "דְּרַב", "הוֹשַׁעְיָה."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 75).take 2 = ["דְּרִבִּי", "יוֹחָנָן."]) else
  false

theorem excluded (m r : Bool) :
    (inPassage «rebbi-hanania-the-brother-of-rav-hoshaia» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 4 = ["הֲלָכָה", "מָקוֹם", "שֶׁמַּזְכִּירִין", "שׁוֹאֲלִין."] ∧
     (words.drop 72).take 5 = ["וְאָמַר", "מִן", "שְׁמֵיהּ", "דְּרִבִּי", "יוֹחָנָן."]) ∧
    (conforms m r = false ↔ m = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

theorem direction  :
    (inPassage «rebbi-hanania-the-brother-of-rav-hoshaia» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 4 = ["כָּאן", "לְהַזְכִּיר", "כָּאן", "לַשְּׁאֵלָה."] ∧
     (words.drop 11).take 3 = ["מָקוֹם", "שֶׁמַּזְכִּירִין", "שׁוֹאֲלִין."]) ∧
    (conforms false true = true ∧ conforms true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HananiaRememberedRainRule
