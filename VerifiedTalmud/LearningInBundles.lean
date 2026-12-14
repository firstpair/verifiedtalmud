import VerifiedTalmud.Catalog
/-! 54b:9–10. The flag marks study in large bundles. Gathering little by little is its opposite. He says he followed the advice and it was fulfilled for him. -/
namespace Talmud.LearningInBundles
open Catalog

def paragraph9 : List String := ["אמר", "(רבה)", "אמר", "רב", "סחורה", "אמר", "רב", "הונא", "מאי", "דכתיב", "(משלי", "יג,", "יא)", "הון", "מהבל", "ימעט", "וקובץ", "על", "יד", "ירבה", "אם", "עושה", "אדם", "תורתו", "חבילות", "חבילות", "מתמעט", "ואם", "לאו", "קובץ", "על", "יד", "ירבה"]
def paragraph10 : List String := ["אמר", "(רבה)", "ידעי", "רבנן", "להא", "מלתא", "ועברי", "עלה", "אמר", "רב", "נחמן", "בר", "יצחק", "אנא", "עבדתה", "ואיקיים", "בידאי:"]

def words : List String := paragraph9 ++ paragraph10
abbrev grows (bundles : Bool) := !bundles

def inPassage (p : Person) : Bool :=
  if p = «rav-sechorah» then decide ((words.drop 3).take 2 = ["רב", "סחורה"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 43).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-sechorah» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 20).take 7 = ["אם", "עושה", "אדם", "תורתו", "חבילות", "חבילות", "מתמעט"]) ∧
    (grows b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-sechorah» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 46).take 4 = ["אנא", "עבדתה", "ואיקיים", "בידאי:"]) ∧
    (grows false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LearningInBundles
