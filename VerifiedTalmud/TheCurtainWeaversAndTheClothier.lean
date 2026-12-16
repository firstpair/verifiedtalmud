import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5:1:22. Compare the two named offices. Eleazar oversees the curtain weavers and Pinchas dresses the high priest. The anecdote names no particular priest. The two amounts are alternatives for the same payment, with the second four gold pieces higher. -/
namespace Talmud.TheCurtainWeaversAndTheClothier
open Catalog

def words : List String := ["אֶלְעָזָר", "עַל", "הַפָּרוֹכוֹת.", "שֶׁהָיָה", "מְמוּנֶּה", "עַל", "אוֹרְגֵי", "פְרָכוֹת.", "פִּנְחָס", "הַמַּלְבִּישׁ.", "שֶׁהָיָה", "מַלְבִּישׁ", "בִּגְדֵי", "כְהוּנָה", "גְּדוֹלָה.", "מַעֲשֶׂה", "בְכֹהֵן", "אֶחָד", "שֶׁהִלְבִּישׁ", "לְאִיסְטְרַטְיוֹט", "אֶחָד", "וְנָתָן", "לוֹ", "שְׁמוֹנָה", "זְהוּבִין.", "וְאִית", "דְּאָמְרִין.", "תְּרֵי", "עָשָׂר", "יְהִב", "לֵיהּ."]

abbrev officer104 (vestments : Bool) := if vestments then «pinchas-the-clothier» else «eleazar-of-the-curtains»
abbrev payment104 (variant : Bool) : Nat := if variant then 12 else 8

def inPassage (p : Person) : Bool :=
  if p = «eleazar-of-the-curtains» then decide ((words.drop 0).take 1 = ["אֶלְעָזָר"]) else
  if p = «pinchas-the-clothier» then decide ((words.drop 8).take 2 = ["פִּנְחָס", "הַמַּלְבִּישׁ."]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «eleazar-of-the-curtains» = true ∧
     inPassage «pinchas-the-clothier» = true ∧
     (words.drop 0).take 8 = ["אֶלְעָזָר", "עַל", "הַפָּרוֹכוֹת.", "שֶׁהָיָה", "מְמוּנֶּה", "עַל", "אוֹרְגֵי", "פְרָכוֹת."] ∧
     (words.drop 8).take 7 = ["פִּנְחָס", "הַמַּלְבִּישׁ.", "שֶׁהָיָה", "מַלְבִּישׁ", "בִּגְדֵי", "כְהוּנָה", "גְּדוֹלָה."]) ∧
    (officer104 v = «pinchas-the-clothier» ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «eleazar-of-the-curtains» = true ∧
     inPassage «pinchas-the-clothier» = true ∧
     (words.drop 15).take 3 = ["מַעֲשֶׂה", "בְכֹהֵן", "אֶחָד"] ∧
     (words.drop 23).take 2 = ["שְׁמוֹנָה", "זְהוּבִין."] ∧
     (words.drop 27).take 4 = ["תְּרֵי", "עָשָׂר", "יְהִב", "לֵיהּ."]) ∧
    (payment104 v = 8 + (if v then 4 else 0) ∧ payment104 false < payment104 true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TheCurtainWeaversAndTheClothier
