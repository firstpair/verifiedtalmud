import VerifiedTalmud.Catalog
/-! 5:3:1–2. The first flag marks intent for those able to eat, the second intent for others as well. The Mishnah validates slaughter for eaters together with non-eaters. In this model only the presence of eaters matters. -/
namespace Talmud.PaschalEatersIntent
open Catalog

def paragraph1 : List String := ["משנה:", "שְׁחָטוֹ", "שֶׁלֹּא", "לְאוֹכְלָיו", "וְשֶׁלֹּא", "לִמְנוּיָיו", "לָעֲרֵלִים", "וְלַטְמֵאִים", "פָּסוּל.", "לְאוֹכְלָיו", "וְשֶׁלֹּא", "לְאוֹכְלָיו", "לִמְנוּיָיו", "וְשֶׁלֹּא", "לִמְנוּיָיו", "לַמּוּלִים", "וְלָעֲרֵלִים", "לַטְּמֵאִים", "וְלַטְּהוֹרִים", "כָּשֵׁר.", "שְׁחָטוֹ", "קוֹדֶם", "לַחֲצוֹת", "פָּסוּל", "שֶׁנֶּאֱמַר", "בּוֹ", "בֵּין", "הָעַרְבָּיִם.", "קוֹדֶם", "לַתָּמִיד", "כָּשֵׁר.", "וּבִלְבַד", "שֶׁיְּהֵא", "אֶחָד", "מְמָרֵס", "בְּדָמוֹ", "עַד", "שֶׁיִּזָּרֵק", "דַּם", "הַתָּמִיד.", "וְאִם", "נִזְרַק", "כָּשֵׁר:"]
def paragraph2 : List String := ["הלכה:", "מְנַיִין", "שֶׁהוּא", "צָרִיךְ", "לְשׁוֹחְטוֹ", "לְאוֹכְלָיו.", "רִבִּי", "יוֹחָנָן", "בְשֵׁם", "רִבִּי", "יִשְׁמָעֵאל.", "אִישׁ", "לְפִי", "אָכְלוֹ", "תָּכֹסּוּ.", "אָמַר", "רִבִּי", "יֹאשִׁיָּה.", "לְשׁוֹן", "סוּרְסֶי", "הוּא", "זֶה.", "כְּאָדָם", "שֶׁהוּא", "אוֹמֵר", "לַחֲבֵירוֹ.", "כּוֹס", "לִי", "אֶת", "הָטְּלֶה", "הַזֶּה."]

def words : List String := paragraph1 ++ paragraph2
abbrev valid (eaters _others : Bool) := eaters

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 50).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 53).take 1 = ["יִשְׁמָעֵאל."]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 60).take 1 = ["יֹאשִׁיָּה."]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 1).take 5 = ["שְׁחָטוֹ", "שֶׁלֹּא", "לְאוֹכְלָיו", "וְשֶׁלֹּא", "לִמְנוּיָיו"]) ∧
    (valid false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (e n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 44).take 5 = ["מְנַיִין", "שֶׁהוּא", "צָרִיךְ", "לְשׁוֹחְטוֹ", "לְאוֹכְלָיו."]) ∧
    (valid e n = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases n <;> decide

end Talmud.PaschalEatersIntent
