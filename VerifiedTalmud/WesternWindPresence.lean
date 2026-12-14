import VerifiedTalmud.Catalog
/-! 25a:11–12. The word has five letters. The reading splits it into a word of four letters and a name of two. Model only the two sides on the east and west axis. A true flag is east. -/
namespace Talmud.WesternWindPresence
open Catalog

def paragraph11 : List String := ["ורבי", "אבהו", "אמר", "שכינה", "במערב", "דא\"ר", "אבהו", "מאי", "אוריה", "אויר", "יה"]
def paragraph12 : List String := ["אמר", "רב", "יהודה", "מאי", "דכתיב", "(דברים", "לב,", "ב)", "יערוף", "כמטר", "לקחי", "זו", "רוח", "מערבית", "שבאה", "מערפו", "של", "עולם"]

def words : List String := paragraph11 ++ paragraph12
abbrev opposite (east : Bool) := !east

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אבהו"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 11).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase (w a b : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 4 = ["מאי", "אוריה", "אויר", "יה"]) ∧
    (w = 5 → a = 4 → b = 2 → a + b = w + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 22).take 7 = ["זו", "רוח", "מערבית", "שבאה", "מערפו", "של", "עולם"]) ∧
    (opposite e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WesternWindPresence
