import VerifiedTalmud.Catalog
/-! 6:2:1–2. Confess. Not recall shame. -/
namespace Talmud.ScapegoatConfession
open Catalog

def paragraph1 : List String := ["משנה:", "בָּא", "לֹו", "אֵצֶל", "שָׂעִיר", "הַמִּשְׁתַּלֵּחַ", "וְסָמַךְ", "שְׁתֵּי", "יָדָיו", "עָלָיו", "וְנִתְוַדֶּה.", "וְכָךְ", "הָיָה", "אוֹמֵר", "אָנָּא", "הַשֵּׁם", "עָווּ", "פָּשְׁעוּ", "חָטְאוּ", "לְפָנֶיךָ", "עַמְּךָ", "בֵּית", "יִשְׂרָאֵל.", "אָנָּא", "הַשֵּׁם", "כַּפֶּר", "נָא", "וְגו׳."]
def paragraph2 : List String := ["הלכה:", "תַּנֵּי", "בַּר", "קַפָּרָא.", "עָווּ", "פָּשְׁעוּ", "חָטְאוּ.", "שֶׁלֹּא", "לְהַזְכִּיר", "גְּנוּיָין", "שֶׁלְיִשְׂרָאֵל."]

def words : List String := paragraph1 ++ paragraph2
abbrev confess5649 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 30).take 2 = ["בַּר", "קַפָּרָא."]) else
  false

theorem textualCase  :
    (inPassage «bar-kappara» = true ∧
     (words.drop 6).take 5 = ["וְסָמַךְ", "שְׁתֵּי", "יָדָיו", "עָלָיו", "וְנִתְוַדֶּה."]) ∧
    (confess5649 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «bar-kappara» = true ∧
     (words.drop 35).take 4 = ["שֶׁלֹּא", "לְהַזְכִּיר", "גְּנוּיָין", "שֶׁלְיִשְׂרָאֵל."]) ∧
    (confess5649 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScapegoatConfession
