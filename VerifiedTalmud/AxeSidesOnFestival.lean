import VerifiedTalmud.Catalog
/-! 31b:3–4. A true flag marks the side called male. The other side is the one the Mishnah forbids. The assumption treats a tool as usable only if both sides are permitted. The Gemara states it in order to dismiss it. -/
namespace Talmud.AxeSidesOnFestival
open Catalog

def paragraph3 : List String := ["ולא", "בקרדום:", "אמר", "רב", "חיננא", "בר", "שלמיא", "משמיה", "דרב", "לא", "שנו", "אלא", "בנקבות", "שלו", "אבל", "בזכרות", "שלו", "מותר"]
def paragraph4 : List String := ["פשיטא", "בקופיץ", "תנן", "מהו", "דתימא", "ה\"מ", "קופיץ", "לחודיה", "אבל", "קרדום", "וקופיץ", "אימא", "מגו", "דהאי", "גיסא", "אסור", "האי", "גיסא", "נמי", "אסור", "קמ\"ל"]

def words : List String := paragraph3 ++ paragraph4
abbrev permitted (maleSide : Bool) := maleSide
abbrev bothAllowed (x y : Bool) := x && y

def inPassage (p : Person) : Bool :=
  if p = «rav-chananiyah-b-shelemya» then decide ((words.drop 4).take 3 = ["חיננא", "בר", "שלמיא"]) else
  if p = «rav» then decide ((words.drop 7).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-chananiyah-b-shelemya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 9 = ["לא", "שנו", "אלא", "בנקבות", "שלו", "אבל", "בזכרות", "שלו", "מותר"]) ∧
    (permitted m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (x y : Bool) :
    (inPassage «rav-chananiyah-b-shelemya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 8 = ["מגו", "דהאי", "גיסא", "אסור", "האי", "גיסא", "נמי", "אסור"]) ∧
    (bothAllowed x y = false ↔ x = false ∨ y = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.AxeSidesOnFestival
