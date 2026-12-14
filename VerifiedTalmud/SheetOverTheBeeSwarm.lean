import VerifiedTalmud.Catalog
/-! 4:2:5–6. Rabbi Hoshaya’s teaching allows it in the sun and in the rain. The passage reconciles it with Rav and Shmuel by where the sheet is placed. Rabbi Bisna reports in the name of Rabbi Yose bar Ḥanina that the weavers’ beams may not be moved. Rav told the hunters to intend the nets as headrests. -/
namespace Talmud.SheetOverTheBeeSwarm
open Catalog

def paragraph5 : List String := ["תַּנֵּי", "רִבִּי", "הוֹשַׁעְיָה.", "נָחִיל", "שֶׁלִּדְבוֹרִין", "פּוֹרְסִין", "עָלֶיהָ", "סַדִּין", "בַּחַמָּה", "מִפְּנֵי", "הַחַמָּה", "וּבַגְּשָׁמִים", "מִפְּנֵי", "הַגְּשָׁמִים.", "מַה", "כְרָב.", "כִּשְׁמוּאֵל.", "כָּאן", "מִלְּמַעֲלָן", "כָּאן", "מִלְּמַטָּן."]
def paragraph6 : List String := ["רִבִּי", "בִּיסְנָא", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה.", "חֲפֵי", "לְסוֹטוֹת", "אָסוּר", "לְטַלְטְלָן.", "מְצַדְתְּא", "הֲוָא", "פְרִיסָן", "וְהָדֵין", "מִשְׁטָרְפָן", "גַּו", "שִׁימְשָׁא.", "אַתּוֹן", "וְשָׁאֲלוּ", "לְרַב.", "מָהוּ", "מְטַלְטְלָתְן.", "אֲמַר", "לוֹן.", "חַשְׁבוֹן", "עֲלֵיהֹן", "מִתְנִינָן", "תּוֹחְתֵי", "רֵשֵׁיכוֹן", "וְשָׁרִי", "לְכוֹן", "מְטַלְטָלְּתָן."]

def words : List String := paragraph5 ++ paragraph6
abbrev maySpread (sun rain : Bool) := sun || rain
abbrev mayMove (weaversBeam intendedForHead : Bool) := !weaversBeam && intendedForHead

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 0).take 3 = ["תַּנֵּי", "רִבִּי", "הוֹשַׁעְיָה."]) else
  if p = «rebbi-bisna» then decide ((words.drop 21).take 2 = ["רִבִּי", "בִּיסְנָא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 25).take 3 = ["יוֹסֵי", "בַּר", "חֲנִינָה."]) else
  if p = «rav» then decide ((words.drop 40).take 2 = ["וְשָׁאֲלוּ", "לְרַב."]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rebbi-bisna» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 6 = ["בַּחַמָּה", "מִפְּנֵי", "הַחַמָּה", "וּבַגְּשָׁמִים", "מִפְּנֵי", "הַגְּשָׁמִים."]) ∧
    (maySpread true r = true ∧ maySpread s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rebbi-bisna» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 2 = ["אָסוּר", "לְטַלְטְלָן."] ∧
     (words.drop 46).take 8 = ["חַשְׁבוֹן", "עֲלֵיהֹן", "מִתְנִינָן", "תּוֹחְתֵי", "רֵשֵׁיכוֹן", "וְשָׁרִי", "לְכוֹן", "מְטַלְטָלְּתָן."]) ∧
    ((mayMove false i = true ↔ i = true) ∧ mayMove true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SheetOverTheBeeSwarm
