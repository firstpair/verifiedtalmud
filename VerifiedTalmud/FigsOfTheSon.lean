import VerifiedTalmud.Catalog
/-! 2:11:3–4. As they came in, uncovered or covered, so that people not say he kept them. Rabbi Yonatan is not linked because the catalog has two candidates. He withheld the white figs because they belonged to his son. -/
namespace Talmud.FigsOfTheSon
open Catalog

def paragraph3 : List String := ["חָדָא", "אִיתָא", "אוֹקְרָת", "תְּאֵנִין", "לְרִבִּי", "יוֹנָתָן.", "אֲמַר", "לָהּ.", "בְּבָעוּ", "מִינָּךְ", "אִי", "אַעַילְתִּינוֹן", "מְיגַלְיָין", "אַפְקִינוֹן", "מְיגַלְיָין.", "וְאִין", "אַעַילְתִּינוֹן", "מְיכַסְיָין", "אַפְקִינוֹן", "מְיכַסְיָין.", "דְּלָא", "יֵימְרוּן", "בִּרְיָיתָא.", "דֵּינָרִין", "יְהָבַת", "לֵיהּ.", "וְאוֹקְרָה", "תְאֵינִין."]
def paragraph4 : List String := ["רִבִּי", "חֲנִינָה", "אָעִיל", "לְרִבִּי", "יוֹנָתָן", "בְּגִינְתֵיהּ", "וְאַייכְלֵיהּ", "תְאֵנִין.", "מִדִּנְפַק", "חֲמָא", "חַד", "אִילָן", "דִּבְרַת", "שׁוּבְעִין", "חִיוְורִין.", "אֲמַר", "לֵיהּ.", "לָמָּה", "לֹא", "אוֹכַלְתָּנִי", "מִן", "אִילֵּין.", "אֲמַר", "לֵיהּ.", "דְּאִינּוּן", "לִבְרִי.", "רִבִּי", "חֲנִינָה", "חָשַׁשׁ", "מִשּׁוּם", "גֶּזֶל", "בְּנוֹ."]

def words : List String := paragraph3 ++ paragraph4
abbrev sameWay (broughtCovered takenCovered : Bool) := broughtCovered == takenCovered
abbrev mayOffer (ownedBySon : Bool) := !ownedBySon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 54).take 3 = ["רִבִּי", "חֲנִינָה", "חָשַׁשׁ"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 10).take 5 = ["אִי", "אַעַילְתִּינוֹן", "מְיגַלְיָין", "אַפְקִינוֹן", "מְיגַלְיָין."]) ∧
    (sameWay a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 54).take 6 = ["רִבִּי", "חֲנִינָה", "חָשַׁשׁ", "מִשּׁוּם", "גֶּזֶל", "בְּנוֹ."]) ∧
    (mayOffer s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FigsOfTheSon
