import VerifiedTalmud.Catalog
/-! 19a:1–2. The female valuation retains exactly one third of the preceding amount. The male valuation retains less than a third. Ḥizkiya quotes a household proverb to explain the contrast. The calculation concerns only the statutory figures. -/
namespace Talmud.ProportionsOfTheOlderAgeValuations
open Catalog

def paragraph1 : List String := ["שבזכר", "ושבנקבה", "מיבעי", "ליה"]
def paragraph2 : List String := ["ומאי", "שנא", "נקבה", "דכי", "מיזקנא", "קיימא", "אתילתא", "ומאי", "שנא", "זכר", "דלא", "קאי", "אתילתא", "אמר", "חזקיה", "אמרי", "אינשי", "סבא", "בביתא", "פאחא", "בביתא", "סבתא", "בביתא", "סימא", "בביתא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev third251 (older adult : Nat) := 3 * older = adult

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 18).take 1 = ["חזקיה"]) else
  false

theorem textualCase  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 6).take 5 = ["נקבה", "דכי", "מיזקנא", "קיימא", "אתילתא"]) ∧
    (third251 10 30) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 11).take 6 = ["ומאי", "שנא", "זכר", "דלא", "קאי", "אתילתא"] ∧
     (words.drop 17).take 4 = ["אמר", "חזקיה", "אמרי", "אינשי"]) ∧
    (¬ third251 15 50 ∧ 3 * 15 < 50) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProportionsOfTheOlderAgeValuations
