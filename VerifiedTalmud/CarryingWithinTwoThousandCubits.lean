import VerifiedTalmud.Catalog
/-! 42a:13–15. The flag chooses the first report of the ruling; the number is a distance in cubits. As first reported he carries within two thousand cubits, which fits neither Rav Naḥman nor Rav Huna. On the emended reading he carries only within four cubits, the same as Rav Huna, so it is restated as a supporting report by Rabbi Ḥiyya bar Rav. Rav Naḥman then tells Rav Huna not to differ with Shmuel. -/
namespace Talmud.CarryingWithinTwoThousandCubits
open Catalog

def paragraph13 : List String := ["חייא", "בר", "רב", "אמר", "מהלך", "אלפים", "אמה", "ומטלטל", "באלפים", "אמה", "כמאן", "דלא", "כרב", "נחמן", "ולא", "כרב", "הונא"]
def paragraph14 : List String := ["אימא", "מטלטל", "בארבע", "אי", "הכי", "היינו", "דרב", "הונא", "אימא", "וכן", "אמר", "רבי", "חייא", "בר", "רב"]
def paragraph15 : List String := ["א\"ל", "רב", "נחמן", "לרב", "הונא", "לא", "תיפלוג", "עליה", "דשמואל", "דתניא", "כוותיה", "דתניא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev mayCarry (firstReading : Bool) (distance : Nat) : Bool := if firstReading then decide (distance ≤ 2000) else decide (distance ≤ 4)

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav» then decide ((words.drop 0).take 4 = ["חייא", "בר", "רב", "אמר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 33).take 4 = ["רב", "נחמן", "לרב", "הונא"]) else
  if p = «rav-huna» then decide ((words.drop 35).take 3 = ["לרב", "הונא", "לא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 39).take 2 = ["עליה", "דשמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 6 = ["מהלך", "אלפים", "אמה", "ומטלטל", "באלפים", "אמה"]) ∧
    (mayCarry true 2000 = true ∧ mayCarry false 2000 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 8 = ["אימא", "מטלטל", "בארבע", "אי", "הכי", "היינו", "דרב", "הונא"]) ∧
    (mayCarry false 4 = true ∧ mayCarry false 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarryingWithinTwoThousandCubits
