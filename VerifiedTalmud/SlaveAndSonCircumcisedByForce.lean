import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:1:10. The verse says “every slave of a man”; the first flag marks a slave, the second an adult. Not an adult son; Rabbi Joḥanan asks about a minor son. The goal covers a son, who is not a slave. -/
namespace Talmud.SlaveAndSonCircumcisedByForce
open Catalog

def words : List String := ["כְּתִיב", "וְכָל", "עֶבֶד", "אִישׁ", "מִקְנַת", "כֶּסֶף", "וגו׳.", "עֶבֶד", "אִישׁ", "אַתְּ", "מוֹהֲלוֹ", "בְּעַל", "כּוֹרְחוֹ.", "בֶּן", "אִישׁ", "אֵין", "אַתְּ", "מוֹהֲלוֹ", "בְּעַל", "כּוֹרְחוֹ.", "רִבִּי", "יוֹחָנָן", "בָּעֵי.", "הָא", "בֶּן", "קָטָן", "אַתְּ", "מוֹהֲלוֹ", "עַל", "כּוֹרְחוֹ.", "אֲפִילוּ", "כִבְנוֹ", "שֶׁלְּאוֹרְכִנֵיס.", "רִבִּי", "חִזְקִיָּה", "בְשֵׁם", "רַבָּא.", "הָא", "כֵינִי.", "מָצָא", "בְתוֹכָהּ", "תִּינּוֹק", "מוּשְׁלָךְ.", "הִטְבִּילוֹ", "לְשׁוּם", "עֶבֶד", "אַתְּ", "מוֹהֲלוֹ", "לְשׁוּם", "עֶבֶד.", "לְשׁוּם", "בֶּן", "חוֹרִין", "אַתְּ", "מוֹהֲלוֹ", "לְשׁוּם", "בֶּן", "חוֹרִין.", "רִבִּי", "יוֹחָנָן", "בָּעֵי.", "לְשׁוּם", "עֶבֶד", "הֲרֵי", "הוּא", "כְעֶבֶד.", "אֲפִילוּ", "כִבְנוֹ", "שֶׁלְּאוֹרְכִנֵיס.", "רִבִּי", "אַבָּהוּ", "וְרִבִּי", "אֶלְעָזָר", "בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָה", "לֹא", "אָמַר", "כֵּן", "אֶלָּא", "וְכָל", "עֶבֶד", "אִישׁ", "מִקְנַת", "כֶּסֶף.", "עַבְדָךְ", "אִישׁ", "אַתְּ", "מוֹהֲלוֹ", "עַל", "כּוֹרְחוֹ.", "בִּנְךָ", "אִישׁ", "אֵין", "אַתְּ", "מוֹהֲלוֹ", "עַל", "כֹּרְחוֹ.", "כְּהָהִיא", "דָמַר", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "יָסָא.", "הַלּוֹקֵחַ", "עֲבָדִים", "עֲרֵילִים", "מִן", "הַגּוֹיִם", "עַל", "מְנָת", "לִמְהוֹל.", "מַה", "נַפְשֵׁךְ.", "כְּעֶבֶד", "אִישׁ", "הוּא", "אַתְּ", "מוֹהֲלָן", "עַל", "כּוֹרְחָן", "עַל", "מְנָת", "שֶׁלֹּא", "לְמוֹהֲלָן.", "כְּבֶן", "אִישׁ", "הוּא", "אֵין", "אַתְּ", "מוֹהֲלוֹ", "עַל", "כּוֹרְחוֹ."]

abbrev byForce (slave adult : Bool) := slave || !adult

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-hizkiyah» then decide ((words.drop 33).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 69).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 71).take 2 = ["וְרִבִּי", "אֶלְעָזָר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 74).take 2 = ["רִבִּי", "הוֹשַׁעְיָה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 35).take 2 = ["בְשֵׁם", "רַבָּא."]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 100).take 2 = ["רִבִּי", "הִילָא"]) else
  if p = «rabbi-assi» then decide ((words.drop 103).take 2 = ["רִבִּי", "יָסָא."]) else
  false

theorem textualCase (a : Bool) :
    (participant «rabbi-abba» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-assi» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 7).take 5 = ["עֶבֶד", "אִישׁ", "אַתְּ", "מוֹהֲלוֹ", "בְּעַל"]) ∧
    (byForce true a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (participant «rabbi-abba» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-assi» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 13).take 6 = ["בֶּן", "אִישׁ", "אֵין", "אַתְּ", "מוֹהֲלוֹ", "בְּעַל"]) ∧
    (byForce false a = !a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SlaveAndSonCircumcisedByForce
