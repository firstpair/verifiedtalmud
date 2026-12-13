import VerifiedTalmud.Catalog
/-! 1:3:14. Interpretations of the Sages’ words “he did nothing.” True denotes freedom, in mother and child order. -/
namespace Talmud.BothFreeOrBothBound
open Catalog

def words : List String := ["הֲרֵי", "אַתְּ", "בַּת", "חוֹרִין", "וּוְלָדָךְ", "עֶבֶד.", "וְולָדָהּ", "כְּיוֹצֵא", "בָהּ.", "דִּבְרֵי", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי.", "וַחֲכָמִים", "אוֹמְרִים.", "לֹא", "עָשָׂה", "כְּלוּם.", "אָמַר", "רִבִּי", "אֶלְעָזָר.", "כָּךְ", "פֵּירְשָׁהּ", "רִבִּי", "הוֹשַׁעְיָה", "אָב", "הַמִּשְׁנָה.", "שְׁנֵיהֶן", "בֶּן", "חוֹרִין.", "רִבִּי", "אִימִּי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "שְׁנֵיהֶן", "עֲבָדִים.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "נִיחָא", "מַחֲלוֹקֶת.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "אֶלְעָזָר", "מָה", "אִיכָּא", "מַחֲלוֹקֶת.", "אֶלָּא", "כֵּינִי.", "דְּבָרָיו", "קַיָימִין.", "דִּבְרֵי", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי.", "וַחֲכָמִים", "אוֹמְרִים.", "לֹא", "עָשָׂה", "כְּלוּם.", "מָהוּ", "לֹא", "עָשָׂה", "כְּלוּם.", "אָמַר", "רִבִּי", "לְעָזָר.", "כָּךְ", "פֵּירְשָׁהּ", "רִבִּי", "הוֹשַׁעְיָה", "אֲבִי", "הַמִּשְׁנָה.", "שְׁנֵיהֶן", "בֶּן", "חוֹרִין.", "רִבִּי", "אִימִּי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "שְׁנֵיהֶן", "עֲבָדִים.", "וּכְרִבִּי.", "דְּרִבִּי", "אָמַר.", "אָדָם", "מְשַׁחְרֵר", "חֲצִי", "עַבְדּוֹ."]

def outcome (p : Person) := (decide (p = «rebbi-hoshaia-the-father-of-the-mishnah»), decide (p = «rebbi-hoshaia-the-father-of-the-mishnah»))

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hoshaia-the-father-of-the-mishnah» then decide ((words.drop 23).take 4 = ["רִבִּי", "הוֹשַׁעְיָה", "אָב", "הַמִּשְׁנָה."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 32).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem equally (p : Person) (h : p = «rebbi-hoshaia-the-father-of-the-mishnah» ∨ p = «rabbi-yochanan-b-napacha») :
    (inPassage «rebbi-hoshaia-the-father-of-the-mishnah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["הֲרֵי", "אַתְּ", "בַּת", "חוֹרִין", "וּוְלָדָךְ", "עֶבֶד."] ∧
     (words.drop 15).take 3 = ["לֹא", "עָשָׂה", "כְּלוּם."]) ∧
    ((outcome p).1 = (outcome p).2 ∧ outcome p ≠ (true,false)) := by
  refine ⟨by decide, ?_⟩
  rcases h with rfl | rfl <;> decide

theorem opposed  :
    (inPassage «rebbi-hoshaia-the-father-of-the-mishnah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 3 = ["שְׁנֵיהֶן", "בֶּן", "חוֹרִין."] ∧
     (words.drop 35).take 2 = ["שְׁנֵיהֶן", "עֲבָדִים."]) ∧
    (outcome «rebbi-hoshaia-the-father-of-the-mishnah» = (true,true) ∧ outcome «rabbi-yochanan-b-napacha» = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothFreeOrBothBound
