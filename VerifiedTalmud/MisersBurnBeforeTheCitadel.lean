import VerifiedTalmud.Catalog
/-! 7:8:2–3. The flags mark that he uses his own wood and that the whole is impure. The burning before the citadel is to publicize that he spoiled it, so he is not heeded if he offers his own wood. Rebbi Ḥama bar Uqba is the catalog entry rebbi-hamai-b-uqba. The flags mark that he burns it before the citadel and that only a minor part is impure. Rebbi Jeremiah in Rebbi Hila’s name says it is to let the next in line know he is a miser. Rebbi Hila is Rabbi Ila (rabbi-ila-jerusalem). -/
namespace Talmud.MisersBurnBeforeTheCitadel
open Catalog

def paragraph2 : List String := ["הלכה:", "רִבִּי", "חָמָא", "בַּר", "עוּקְבָּה", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "כְּדֵי", "לְפַרְסְמוֹ.", "לְהוֹדִיעַ", "שֶׁקִּילְקֵל", "בּוֹ.", "אָמַר.", "הֲרֵינִי", "שׂוֹרְפוֹ", "לִפְנֵי", "הַבִּירָה", "מֵעֲצֵי", "עַצְמוֹ.", "אֵין", "שׁוֹמְעִין", "לוֹ.", "לֹא", "צוֹרְכְה", "דְלֹא.", "[אָמַר.]", "הֲרֵינִי", "שׂוֹרְפוֹ", "עַל", "גַּגִּי", "מֵעֲצֵי", "עַצְמִי.", "כָּל", "שֶׁכֵּן", "אֵין", "שׁוֹמְעִין", "לוֹ."]
def paragraph3 : List String := ["רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "הִילָא.", "לְהוֹדִיעַ", "לָבֹא", "אַחֲרָיו", "שֶׁהוּא", "צֵויקָן.", "תֵּדַע", "לָךְ.", "בְּכָל", "אָתָר", "לֹא", "צָוַוח", "לֵיהּ", "צֵוייקָן.", "וָכָא", "אַתְּ", "צָוַוח", "לֵיהּ", "צֵוייקָן.", "קַל", "הֵיקִלוּ", "בָּאַכְסְנַיי."]

def words : List String := paragraph2 ++ paragraph3
abbrev mayBurnAtCitadel (ownWood fullyImpure : Bool) : Bool := fullyImpure && !ownWood
abbrev calledMiser (atCitadel minorPartImpure : Bool) : Bool := atCitadel && minorPartImpure

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hamai-b-uqba» then decide ((words.drop 1).take 4 = ["רִבִּי", "חָמָא", "בַּר", "עוּקְבָּה"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 6).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 40).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 43).take 2 = ["רִבִּי", "הִילָא."]) else
  false

theorem textualCase (o f : Bool) :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 16).take 9 = ["הֲרֵינִי", "שׂוֹרְפוֹ", "לִפְנֵי", "הַבִּירָה", "מֵעֲצֵי", "עַצְמוֹ.", "אֵין", "שׁוֹמְעִין", "לוֹ."]) ∧
    (mayBurnAtCitadel o f = true ↔ o = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> decide

theorem consequence (a m : Bool) :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 45).take 5 = ["לְהוֹדִיעַ", "לָבֹא", "אַחֲרָיו", "שֶׁהוּא", "צֵויקָן."]) ∧
    (calledMiser a m = true ↔ a = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

end Talmud.MisersBurnBeforeTheCitadel
