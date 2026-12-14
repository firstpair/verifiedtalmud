import VerifiedTalmud.Catalog
/-! 8a:5. A true flag denotes the lamp and a false flag the torch. The test is whether the light can be brought into holes and cracks. Rav Zevid’s test asks whether the light falls ahead of the searcher. Both tests favor the lamp. The paragraph gives two further explanations that are not modeled. -/
namespace Talmud.LampVersusTorch
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "זה", "יכול", "להכניסו", "לחורין", "ולסדקין", "וזה", "אינו", "יכול", "להכניסו", "לחורין", "ולסדקין", "רב", "זביד", "אמר", "זה", "אורו", "לפניו", "וזה", "אורו", "לאחריו", "רב", "פפא", "אמר", "האי", "בעית", "והאי", "לא", "בעית", "רבינא", "אמר", "האי", "משך", "נהורא", "והאי", "מיקטף", "איקטופי:"]

abbrev fits (lamp : Bool) := lamp
abbrev lightAhead (lamp : Bool) := lamp

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rav-zevid» then decide ((words.drop 17).take 1 = ["זביד"]) else
  if p = «rav-pappa» then decide ((words.drop 25).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 11 = ["זה", "יכול", "להכניסו", "לחורין", "ולסדקין", "וזה", "אינו", "יכול", "להכניסו", "לחורין", "ולסדקין"]) ∧
    (fits a ≠ fits b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 19).take 6 = ["זה", "אורו", "לפניו", "וזה", "אורו", "לאחריו"]) ∧
    ((fits a = true ∧ lightAhead a = true) ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LampVersusTorch
