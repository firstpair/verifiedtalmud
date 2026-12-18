import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:5:6. Encode the two stated parental species by booleans. Treat the two indications in this historical report as exhaustive for the model. The account reverses the order of the parents without changing the pair of species. Both alternatives have exactly one horse parent. Only the order of the parents selects the requested case under the descriptions given here. -/
namespace Talmud.ManaAndTheTwoParentDescriptions
open Catalog

def words : List String := ["הָאֵשׁ", "וְהַכִּלְאַיִם", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "נִבְרְאוּ", "מִשֵּׁשֶׁת", "יְמֵי", "בְרֵאשִׁית", "אֲבָל", "עָלוּ", "בְּמַחְשָׁבָה", "מִשֵּׁשֶׁת", "יְמֵי", "בְרֵאשִׁית.", "הַכִּלְאַיִם", "וּבְנֵי", "צִבְעוֹן", "אַיָּה", "וַעֲנָה", "הוּא", "עֲנָה", "אֲשֶׁר", "מָצָא", "אֵת", "הַיֵּמִים", "בַּמִּדְבָּר.", "מַהוּ", "יֵימִים.", "רִבִּי", "יְהוּדָה", "בֶּן", "סִימוֹן", "אוֹמֵר", "הֶמִיּוֹנֹס", "וְרַבָּנָן", "אָמְרִין", "הֵיימִיס.", "חֶצְיוֹ", "סוּס", "וְחֶצְיוֹ", "חֲמוֹר.", "וְאֵילוּ", "הֵן", "הַסִּימָנִין.", "אָמַר", "רִבִּי", "יְהוּדָה", "כָּל", "שֶׁאָזְנָיו", "קְטָנוֹת", "אִמּוֹ", "סוּס", "וְאָבִיו", "חֲמוֹר.", "גְּדוֹלוֹת", "אִמּוֹ", "חֲמוֹרָה", "וְאָבִיו", "סוּס.", "רִבִּי", "מָנָא", "מְפַקֵּד", "לְאִילֵּין", "דִּנְשִׂיאָה", "אִין", "בְּעִיתוּן", "מִיזְבּוֹן", "מוּלִיוֹן", "תְּהוֹן", "זְבַנִּין", "אִילֵּין", "דְּאוּדְנֵיהוֹן", "דְּקִיקִין", "שֶׁאִמּוֹ", "סוּסָה", "וְאָבִיו", "חֲמוֹר."]

def parents (small : Bool) := (small,!small)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 61).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 47).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «zibeon-son-of-seir» then decide ((words.drop 18).take 1 = ["צִבְעוֹן"]) else
  if p = «aiah-son-of-zibeon» then decide ((words.drop 19).take 1 = ["אַיָּה"]) else
  if p = «anah-son-of-zibeon» then decide ((words.drop 20).take 1 = ["וַעֲנָה"]) else
  if p = «rebbi-yehudah-b-rebbi-simon» then decide ((words.drop 30).take 4 = ["רִבִּי", "יְהוּדָה", "בֶּן", "סִימוֹן"]) else
  if p = «rabbi-yonah» then decide ((words.drop 46).take 4 = ["אָמַר", "רִבִּי", "יְהוּדָה", "כָּל"]) else
  false

theorem textualCase (x : Bool) :
    (participant «zibeon-son-of-seir» = true ∧
     participant «aiah-son-of-zibeon» = true ∧
     participant «anah-son-of-zibeon» = true ∧
     participant «rebbi-yehudah-b-rebbi-simon» = true ∧
     participant «rabbi-yonah» = true) ∧
    ((inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 49).take 7 = ["כָּל", "שֶׁאָזְנָיו", "קְטָנוֹת", "אִמּוֹ", "סוּס", "וְאָבִיו", "חֲמוֹר."] ∧
     (words.drop 56).take 5 = ["גְּדוֹלוֹת", "אִמּוֹ", "חֲמוֹרָה", "וְאָבִיו", "סוּס."]) ∧
    (parents (!x) = (parents x).swap ∧ (parents x).1 ≠ (parents x).2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Bool) :
    (participant «zibeon-son-of-seir» = true ∧
     participant «aiah-son-of-zibeon» = true ∧
     participant «anah-son-of-zibeon» = true ∧
     participant «rebbi-yehudah-b-rebbi-simon» = true ∧
     participant «rabbi-yonah» = true) ∧
    ((inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 39).take 4 = ["חֶצְיוֹ", "סוּס", "וְחֶצְיוֹ", "חֲמוֹר."] ∧
     (words.drop 73).take 6 = ["דְּאוּדְנֵיהוֹן", "דְּקִיקִין", "שֶׁאִמּוֹ", "סוּסָה", "וְאָבִיו", "חֲמוֹר."]) ∧
    (((parents x).1 = true ∧ (parents x).2 = false) ↔ parents x = parents true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ManaAndTheTwoParentDescriptions
