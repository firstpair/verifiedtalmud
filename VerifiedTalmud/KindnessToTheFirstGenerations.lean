import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5:1:5. The verse calls the act ḥesed; the reading takes it as a kindness done so that the world could be built. They are listed in the order of the paragraph. -/
namespace Talmud.KindnessToTheFirstGenerations
open Catalog

def words : List String := ["הִתְרֵיתֶם", "בּוֹ.", "מְנַיִין", "לְהַתְרָיָיה.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "יוֹנָתָן.", "וְאִישׁ", "אֲשֶׁר", "יִקַּח", "אֶת", "אֲחוֹתוֹ.", "חֶסֶד", "הוּא.", "אָמַר", "רִבִּי", "בּוּן.", "קַיִן", "נָשָׂא", "אֲחוֹתוֹ.", "הֶבֶל", "נָשָׂא", "אֲחוֹתוֹ.", "חֶסֶד", "עָשִׂיתִי", "עִם", "הָרִאשׁוֹנִים", "שֶׁיִיבָּנֶה", "עוֹלָם", "מֵהֶן.", "כִּי", "אָמַרְתִּי", "עוֹלָם", "חֶסֶד", "יִבָּנֶה."]

abbrev allowedThen (firstGeneration worldToBeBuilt : Bool) := firstGeneration && worldToBeBuilt
def marriedSister (n : Nat) : Person := if n = 0 then «cain» else «abel»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 5).take 3 = ["שְׁמוּאֵל", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-yonatan-reported-by-shmuel-bar-nahmani» then decide ((words.drop 9).take 2 = ["רִבִּי", "יוֹנָתָן."]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 19).take 2 = ["רִבִּי", "בּוּן."]) else
  if p = «cain» then decide ((words.drop 21).take 1 = ["קַיִן"]) else
  if p = «abel» then decide ((words.drop 24).take 1 = ["הֶבֶל"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «cain» = true ∧
     inPassage «abel» = true ∧
     (words.drop 27).take 6 = ["חֶסֶד", "עָשִׂיתִי", "עִם", "הָרִאשׁוֹנִים", "שֶׁיִיבָּנֶה", "עוֹלָם"]) ∧
    (allowedThen g true = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «cain» = true ∧
     inPassage «abel» = true ∧
     (words.drop 21).take 2 = ["קַיִן", "נָשָׂא"]) ∧
    (marriedSister 0 = «cain» ∧ marriedSister 1 = «abel») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KindnessToTheFirstGenerations
