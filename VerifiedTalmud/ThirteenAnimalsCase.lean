import VerifiedTalmud.Catalog
/-! 10b:2–3. The flag records that the knife was used to break a bone after the slaughter. Rav Yosef’s case involved thirteen animals. The second proposal exempts the first one. -/
namespace Talmud.ThirteenAnimalsCase
open Catalog

def paragraph2 : List String := ["והילכתא", "כוותיה", "דרב", "הונא", "כשלא", "שיבר", "בה", "עצם", "והילכתא", "כוותיה", "דרב", "חסדא", "כששיבר", "בה", "עצם", "מכלל", "דרב", "חסדא", "אע\"ג", "דלא", "שיבר", "בה", "עצם", "אלא", "במאי", "איפגים", "אימא", "בעצם", "דמפרקת", "איפגים"]
def paragraph3 : List String := ["הוה", "עובדא", "וטרף", "רב", "יוסף", "עד", "תליסר", "חיותא", "כמאן", "כרב", "הונא", "ואפילו", "בקמייתא", "לא", "כרב", "חסדא", "ולבר", "מקמייתא"]

def words : List String := paragraph2 ++ paragraph3
abbrev followsHuna (brokeBone : Bool) := !brokeBone

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 2 = ["דרב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 10).take 2 = ["דרב", "חסדא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 33).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 15 = ["והילכתא", "כוותיה", "דרב", "הונא", "כשלא", "שיבר", "בה", "עצם", "והילכתא", "כוותיה", "דרב", "חסדא", "כששיבר", "בה", "עצם"]) ∧
    (followsHuna b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 32).take 6 = ["וטרף", "רב", "יוסף", "עד", "תליסר", "חיותא"]) ∧
    (n = 13 → n - 1 = 12) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirteenAnimalsCase
