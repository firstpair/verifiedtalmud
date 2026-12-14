import VerifiedTalmud.Catalog
/-! 49b:7–9. The flags mark fat permitted to eat and fat that presses tight. That fat does not press tight, so it does not seal however permitted it is. The flags mark Rav Sheshet’s view that forbidden fat also seals and the principle that the Torah spares Israel’s money. Rava gives both. -/
namespace Talmud.FatThatSealsAPerforation
open Catalog

def paragraph7 : List String := ["בעי", "רבי", "זירא", "חלב", "חיה", "מאי", "דוקא", "אמר", "חלב", "טהור", "סותם", "והאי", "נמי", "טהור", "הוא", "או", "דלמא", "משום", "דמהדק", "והאי", "לא", "מהדק"]
def paragraph8 : List String := ["אמר", "אביי", "מאי", "תיבעי", "ליה", "נהי", "דשרי", "באכילה", "אהדוקי", "לא", "מהדק"]
def paragraph9 : List String := ["ההוא", "נקב", "דסתמה", "חלב", "טמא", "דאתא", "לקמיה", "דרבא", "אמר", "רבא", "למאי", "ניחוש", "לה", "חדא", "דהא", "אמר", "רב", "ששת", "חלב", "טמא", "נמי", "סותם", "ועוד", "התורה", "חסה", "על", "ממונם", "של", "ישראל", "א\"ל", "רב", "פפא", "לרבא", "רב", "ואיסורא", "דאורייתא", "ואת", "אמרת", "התורה", "חסה", "על", "ממונן", "של", "ישראל"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev seals (pureFat pressesTight : Bool) := pureFat && pressesTight
abbrev kosherDespiteImpureFat (sheshetView sparesMoney : Bool) := sheshetView || sparesMoney

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["בעי", "רבי", "זירא"]) else
  if p = «abaye» then decide ((words.drop 22).take 3 = ["אמר", "אביי", "מאי"]) else
  if p = «rava» then decide ((words.drop 41).take 3 = ["אמר", "רבא", "למאי"]) else
  if p = «rav-sheshet» then decide ((words.drop 49).take 3 = ["רב", "ששת", "חלב"]) else
  if p = «rav-pappa» then decide ((words.drop 62).take 3 = ["א\"ל", "רב", "פפא"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 27).take 6 = ["נהי", "דשרי", "באכילה", "אהדוקי", "לא", "מהדק"]) ∧
    (seals p false = false ∧ (seals true t = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (s m : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 46).take 16 = ["חדא", "דהא", "אמר", "רב", "ששת", "חלב", "טמא", "נמי", "סותם", "ועוד", "התורה", "חסה", "על", "ממונם", "של", "ישראל"]) ∧
    (kosherDespiteImpureFat s m = false ↔ s = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.FatThatSealsAPerforation
