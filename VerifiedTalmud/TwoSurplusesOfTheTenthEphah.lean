import VerifiedTalmud.Catalog
/-! 2:4:2. In the two cases distinguished by the reply, disagreement about assignment to voluntary offerings concerns the personal tenth of an ephah alone. Reading the Mishnah as the ordinary sinner’s offering makes its destination compatible with both reported positions. The unrestricted reading would conflict with Rabbi Yoḥanan’s ruling. -/
namespace Talmud.TwoSurplusesOfTheTenthEphah
open Catalog

def words : List String := ["הלכה:", "מוֹתַר", "שְׁקָלִים", "חוּלִין", "כול׳.", "אָמַר", "רִבִּי", "יוֹסָה.", "עַד", "דַּאֲנָא", "תַמָּן", "שְׁמָעִית", "קָל", "רַב", "יְהוּדָה", "שְׁאַל", "לִשְׁמוּאֵל.", "הִפְרִישׁ", "שִׁקְלוֹ", "וָמֵת.", "אֲמַר", "לֵיהּ.", "יִפְּלוּ", "לִנְדָבָה.", "מוֹתַר", "עֲשִׂירִית", "הָאֵיפָה", "שֶׁלּוֹ.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "יוֹלִיכֵם", "לְיַם", "הַמֶּלַח.", "רִבִּי", "לָעְזָר", "אָמַר.", "יִפְּלוּ", "לִנְדָבָה.", "מַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן.", "מוֹתַר", "שְׁקָלִים", "חוּלִין.", "מוֹתַר", "עֲשִׂירִית", "הָאֵיפָה", "מוֹתַר", "קִינֵּי", "זָבִים", "קִינֵּי", "זָבוֹת", "מוֹתַר", "קִינֵּי", "יוֹלְדוֹת", "חַטָּאוֹת", "וַאֲשָׁמוֹת", "מוֹתָרָן", "נְדָבָה.", "מַה", "עֲבַד", "לָהּ", "רִבִּי", "יוֹחָנָן.", "פָּתַר", "לָהּ", "מוֹתַר", "עֲשִׂירִית", "הָאֵיפָה", "שֶׁלְמִנְחַת", "חוֹטֵא", "שֶׁלְכָּל", "יִשְׂרָאֵל."]

def voluntary (yohanan ordinary : Bool) := !yohanan || ordinary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 34).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 24).take 4 = ["מוֹתַר", "עֲשִׂירִית", "הָאֵיפָה", "שֶׁלּוֹ."] ∧
     (words.drop 28).take 11 = ["רִבִּי", "יוֹחָנָן", "אָמַר.", "יוֹלִיכֵם", "לְיַם", "הַמֶּלַח.", "רִבִּי", "לָעְזָר", "אָמַר.", "יִפְּלוּ", "לִנְדָבָה."]) ∧
    (voluntary true o ≠ voluntary false o ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 62).take 5 = ["מַה", "עֲבַד", "לָהּ", "רִבִּי", "יוֹחָנָן."] ∧
     (words.drop 67).take 9 = ["פָּתַר", "לָהּ", "מוֹתַר", "עֲשִׂירִית", "הָאֵיפָה", "שֶׁלְמִנְחַת", "חוֹטֵא", "שֶׁלְכָּל", "יִשְׂרָאֵל."]) ∧
    ((voluntary true o = true ∧ voluntary false o = true) ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoSurplusesOfTheTenthEphah
