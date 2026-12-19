import VerifiedTalmud.Catalog
/-! 7:8:1. For a valid portion of a positive whole, treat all or a strict majority as the public case. Rabbi Ḥama bar Ukva in Rabbi Yose ben Ḥanina’s name explains the publicity. Leave the exact half outside the comparison. A smaller portion normally uses private wood. The economy case can use the public site instead. Rabbi Yirmeya in Rabbi Hila’s name discusses the designation given to this person. -/
namespace Talmud.BurningThePassoverRemainder
open Catalog

def words : List String := ["משנה:", "נִטְמָא", "שָׁלֵם", "אוֹ", "רוּבּוֹ", "שׂוֹרְפִין", "אוֹתוֹ", "לִפְנֵי", "הַבִּירָה", "מֵעֲצֵי", "הַמַּעֲרָכָה.", "נִטְמָא", "מִיעוּטוֹ", "וְהַנּוֹתָר", "שׂוֹרְפִין", "אוֹתוֹ", "בְחַצְרוֹתֵיהֶן", "אוֹ", "עַל", "גַּגּוֹתֵיהֶן", "מֵעֲצֵי", "עַצְמָן.", "הַצַּיְקָנִין", "שׂוֹרְפִין", "אוֹתוֹ", "לִפְנֵי", "הַבִּירָה", "בִּשְׁבִיל", "לֵיהָנוֹת", "מֵעֲצֵי", "הַמַּעֲרָכָה:"]

def context7s8p2 : List String := ["הלכה:", "רִבִּי", "חָמָא", "בַּר", "עוּקְבָּה", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "כְּדֵי", "לְפַרְסְמוֹ.", "לְהוֹדִיעַ", "שֶׁקִּילְקֵל", "בּוֹ.", "אָמַר.", "הֲרֵינִי", "שׂוֹרְפוֹ", "לִפְנֵי", "הַבִּירָה", "מֵעֲצֵי", "עַצְמוֹ.", "אֵין", "שׁוֹמְעִין", "לוֹ.", "לֹא", "צוֹרְכְה", "דְלֹא.", "[אָמַר.]", "הֲרֵינִי", "שׂוֹרְפוֹ", "עַל", "גַּגִּי", "מֵעֲצֵי", "עַצְמִי.", "כָּל", "שֶׁכֵּן", "אֵין", "שׁוֹמְעִין", "לוֹ."]
def context7s8p3 : List String := ["רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "הִילָא.", "לְהוֹדִיעַ", "לָבֹא", "אַחֲרָיו", "שֶׁהוּא", "צֵויקָן.", "תֵּדַע", "לָךְ.", "בְּכָל", "אָתָר", "לֹא", "צָוַוח", "לֵיהּ", "צֵוייקָן.", "וָכָא", "אַתְּ", "צָוַוח", "לֵיהּ", "צֵוייקָן.", "קַל", "הֵיקִלוּ", "בָּאַכְסְנַיי."]
def atCitadel (bad total : Nat) (economize : Bool) :=
  decide (total < 2*bad) || economize
def inPassage (p : Person) : Bool :=
  if p = «rebbi-hamai-b-uqba» then decide ((context7s8p2.drop 1).take 4 = ["רִבִּי", "חָמָא", "בַּר", "עוּקְבָּה"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context7s8p2.drop 6).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה."]) else
  if p = «rabbi-yirmeyah» then decide ((context7s8p3.drop 0).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-ila-jerusalem» then decide ((context7s8p3.drop 3).take 2 = ["רִבִּי", "הִילָא."]) else
  false

theorem textualCase (b n : Nat) :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 1).take 10 = ["נִטְמָא", "שָׁלֵם", "אוֹ", "רוּבּוֹ", "שׂוֹרְפִין", "אוֹתוֹ", "לִפְנֵי", "הַבִּירָה", "מֵעֲצֵי", "הַמַּעֲרָכָה."] ∧
     (words.drop 11).take 2 = ["נִטְמָא", "מִיעוּטוֹ"]) ∧
    (n > 0 → b ≤ n → 2*b ≠ n → (atCitadel b n false = true ↔ b = n ∨ n < 2*b)) := by
  refine ⟨by decide, ?_⟩
  simp [atCitadel] <;> omega

theorem consequence (b n : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 13).take 9 = ["וְהַנּוֹתָר", "שׂוֹרְפִין", "אוֹתוֹ", "בְחַצְרוֹתֵיהֶן", "אוֹ", "עַל", "גַּגּוֹתֵיהֶן", "מֵעֲצֵי", "עַצְמָן."] ∧
     (words.drop 22).take 5 = ["הַצַּיְקָנִין", "שׂוֹרְפִין", "אוֹתוֹ", "לִפְנֵי", "הַבִּירָה"]) ∧
    (2*b < n → atCitadel b n false = false ∧ atCitadel b n true = true) := by
  refine ⟨by decide, ?_⟩
  simp [atCitadel] <;> omega

end Talmud.BurningThePassoverRemainder
