import VerifiedTalmud.Catalog
/-! 5:1:6. The flag records the owners designating the nets as pillows. The opening ruling in Rabbi Yose ben Ḥanina’s name forbids moving a different object. The model applies Rav’s distinction only. -/
namespace Talmud.NetsAsPillows
open Catalog

def words : List String := ["רִבִּי", "בִּיסְנָא", "בְשֵׁם", "רִבִּי", "יוֹסֵה", "בֶּן", "חֲנִינָה.", "חֲפֵי", "לְסוֹטוֹת", "אָסוּר", "לְטַלְטְלָן.", "מְצַדְתְּא", "הַוְויָין", "פְרִיסִין", "וְהַוְיָין", "מִשְׁתַּרְפָן", "גַּו", "שִׁמְשָׁא.", "אַתּוֹן", "שָׁאֲלוּן", "לְרַב.", "מָהוּ", "מְטַלְטַלְתּוֹן.", "אֲמַר", "לוֹן.", "[אָסוּר", "לִיגַּע", "בְּהוֹן.]", "חַשְׁבִין", "עֲלֵיהוֹן", "מִתְנַנִּין", "תְּוֹחְתֵּי", "רֵאשֵׁיכוֹן", "וְשָׁרִי", "לְכוֹן", "מְטַלְטָלְּתוֹן."]

abbrev mayMove (designated : Bool) := designated

def inPassage (p : Person) : Bool :=
  if p = «rebbi-bisna» then decide ((words.drop 1).take 1 = ["בִּיסְנָא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 4).take 3 = ["יוֹסֵה", "בֶּן", "חֲנִינָה."]) else
  if p = «rav» then decide ((words.drop 20).take 1 = ["לְרַב."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-bisna» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav» = true ∧
     (words.drop 21).take 2 = ["מָהוּ", "מְטַלְטַלְתּוֹן."] ∧
     (words.drop 28).take 8 = ["חַשְׁבִין", "עֲלֵיהוֹן", "מִתְנַנִּין", "תְּוֹחְתֵּי", "רֵאשֵׁיכוֹן", "וְשָׁרִי", "לְכוֹן", "מְטַלְטָלְּתוֹן."]) ∧
    (mayMove d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rebbi-bisna» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["חֲפֵי", "לְסוֹטוֹת", "אָסוּר", "לְטַלְטְלָן."]) ∧
    (mayMove a ≠ mayMove b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NetsAsPillows
