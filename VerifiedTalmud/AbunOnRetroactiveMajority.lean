import VerifiedTalmud.Catalog
/-! 1:2:22. Within the period at issue, compare the earlier status with the status from the appearance of signs onward. Abun gives the retroactive answer. Abun reads Resh Lakish in line with Yose son of Judah. Keep that named tanna distinct from the unqualified Yose asking the question. -/
namespace Talmud.AbunOnRetroactiveMajority
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "בָּעֵי.", "עָמְדוּ", "בוֹ", "בִשְׁעַת", "סֵימָנִין.", "לְמַפְרֵיעוֹ", "הוּא", "נַעֲשֶׂה", "אִישׁ", "אוֹ", "מִיכָּן", "וְלָבֹא.", "אָמַר", "לֵיהּ", "רִבִּי", "אָבוּן.", "פְּשִׁיטָא", "לֵיהּ", "לְמַפְרֵיעוֹ", "הוּא", "נַעֲשֶׂה", "אִישׁ", "כָּל", "שֶׁכֵּן", "לָבֹא.", "דּוּ", "פָתַר", "לָהּ", "הָדָא", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יוּדָה.", "וְלָמָּה", "לֵית", "רִבִּי", "יוֹסֵי", "פָּתַר", "הָדָא", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה.", "אָמַר", "רִבִּי", "מָנָא.", "דְּהוּא", "צְרִיכָה", "לֵיהּ.", "רִבִּי", "יוֹסֵי", "בָּעֵי", "קוֹמִי.", "עָמְדוּ", "בּוֹ", "בִשְׁעַת", "סֵימָנִין.", "לְמַפְרֵיעוֹ", "הוּא", "נַעֲשֶׂה", "אִישׁ", "אוֹ", "מִיכָּן", "וְלָבֹא.", "נִיחָא", "אַלְמָנָה.", "וּגְרוּשָׁה.", "תִּיפְתָּר", "שֶׁבָּא", "עָלֶיהָ", "מִשֶּׁהִגְדִּיל.", "נָתַן", "לָהּ", "גֵּט.", "חֲלִיצָה.", "תִּיפְתָּר", "שֶׁבָּא", "עָלֶיהָ", "וָמֵת", "וְחָלְצוּ", "לָהּ", "אַחִים", "וְעַל", "יָדָם", "הִיא", "נַעֲשֵׂית", "חֲלוּצָה.", "מֵעַתָּה", "אֲפִילוּ", "פָּחוֹת", "מִבֶּן", "תֵּשַׁע.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "אֶבְדוֹמָא.", "וְכֵינִי.", "אֶלָּא", "בְגִין", "דְּתַנָּא", "כּוּלְהוֹן", "תֵּשַׁע.", "תַּנָּא", "אוֹף", "הֲדָא", "עִמְּהוֹן."]

abbrev adult1222 (retroactive beforeSigns : Bool) := retroactive || !beforeSigns
abbrev reading1222 := («rabbi-abun-jerusalem», «rabbi-shimon-b-lakish», «rabbi-yose-b-yehudah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 16).take 2 = ["רִבִּי", "אָבוּן."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 31).take 4 = ["דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 35).take 4 = ["כְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יוּדָה."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 7).take 7 = ["לְמַפְרֵיעוֹ", "הוּא", "נַעֲשֶׂה", "אִישׁ", "אוֹ", "מִיכָּן", "וְלָבֹא."] ∧
     (words.drop 18).take 9 = ["פְּשִׁיטָא", "לֵיהּ", "לְמַפְרֵיעוֹ", "הוּא", "נַעֲשֶׂה", "אִישׁ", "כָּל", "שֶׁכֵּן", "לָבֹא."]) ∧
    (adult1222 true b ≠ adult1222 false b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 27).take 12 = ["דּוּ", "פָתַר", "לָהּ", "הָדָא", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יוּדָה."]) ∧
    (reading1222.1 = «rabbi-abun-jerusalem» ∧ reading1222.2 = («rabbi-shimon-b-lakish»,«rabbi-yose-b-yehudah») ∧ adult1222 true true = true ∧ adult1222 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbunOnRetroactiveMajority
