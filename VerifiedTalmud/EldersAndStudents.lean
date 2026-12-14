import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 17b:4–5. The first list of those who argued before the Sages has four names and his version has five. A true flag selects Sura. The pairs are recorded in the order the text gives them. -/
namespace Talmud.EldersAndStudents
open Catalog

def paragraph4 : List String := ["למידין", "לפני", "חכמים", "לוי", "מרבי", "דנין", "לפני", "חכמים", "שמעון", "בן", "עזאי", "ושמעון", "בן", "זומא", "וחנן", "המצרי", "וחנניא", "בן", "חכינאי", "רב", "נחמן", "בר", "יצחק", "מתני", "חמשה", "שמעון", "שמעון", "ושמעון", "חנן", "וחנניה"]
def paragraph5 : List String := ["רבותינו", "שבבבל", "רב", "ושמואל", "רבותינו", "שבארץ", "ישראל", "רבי", "אבא", "דייני", "גולה", "קרנא", "דייני", "דארץ", "ישראל", "רבי", "אמי", "ורבי", "אסי", "דייני", "דפומבדיתא", "רב", "פפא", "בר", "שמואל", "דייני", "דנהרדעא", "רב", "אדא", "בר", "מניומי", "סבי", "דסורא", "רב", "הונא", "ורב", "חסדא", "סבי", "דפומבדיתא", "רב", "יהודה", "ורב", "עינא", "חריפי", "דפומבדיתא", "עיפה", "ואבימי", "בני", "רחבה", "אמוראי", "דפומבדיתא", "רבה", "ורב", "יוסף", "אמוראי", "דנהרדעי", "רב", "חמא"]

def words : List String := paragraph4 ++ paragraph5
abbrev elders (sura : Bool) : Person × Person := if sura then («rav-huna»,«rav-chisda») else («rav-yehudah-b-yechezkel»,«rav-eina»)

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 8).take 3 = ["שמעון", "בן", "עזאי"]) else
  if p = «shimon-b-zoma» then decide ((words.drop 11).take 3 = ["ושמעון", "בן", "זומא"]) else
  if p = «chanan-the-egyptian» then decide ((words.drop 14).take 2 = ["וחנן", "המצרי"]) else
  if p = «rabbi-hananyah-b-hakhinai» then decide ((words.drop 16).take 3 = ["וחנניא", "בן", "חכינאי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 20).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rav» then decide ((words.drop 32).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 33).take 1 = ["ושמואל"]) else
  if p = «karna» then decide ((words.drop 41).take 1 = ["קרנא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 46).take 1 = ["אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 48).take 1 = ["אסי"]) else
  if p = «rav-pappa-b-shmuel» then decide ((words.drop 52).take 3 = ["פפא", "בר", "שמואל"]) else
  if p = «rav-huna» then decide ((words.drop 64).take 1 = ["הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 66).take 1 = ["חסדא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 69).take 3 = ["רב", "יהודה", "ורב"]) else
  if p = «rav-eina» then decide ((words.drop 72).take 1 = ["עינא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 81).take 3 = ["רבה", "ורב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 83).take 1 = ["יוסף"]) else
  false

theorem textualCase (f g : Nat) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     inPassage «chanan-the-egyptian» = true ∧
     inPassage «rabbi-hananyah-b-hakhinai» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «karna» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rav-pappa-b-shmuel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-eina» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 8).take 11 = ["שמעון", "בן", "עזאי", "ושמעון", "בן", "זומא", "וחנן", "המצרי", "וחנניא", "בן", "חכינאי"] ∧
     (words.drop 23).take 2 = ["מתני", "חמשה"]) ∧
    (f = 4 → g = 5 → g - f = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     inPassage «chanan-the-egyptian» = true ∧
     inPassage «rabbi-hananyah-b-hakhinai» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «karna» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rav-pappa-b-shmuel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-eina» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 61).take 6 = ["סבי", "דסורא", "רב", "הונא", "ורב", "חסדא"] ∧
     (words.drop 67).take 6 = ["סבי", "דפומבדיתא", "רב", "יהודה", "ורב", "עינא"]) ∧
    (elders false = («rav-yehudah-b-yechezkel»,«rav-eina») ∧ elders true = («rav-huna»,«rav-chisda»)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EldersAndStudents
