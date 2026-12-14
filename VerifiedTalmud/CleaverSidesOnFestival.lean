import VerifiedTalmud.Catalog
/-! 31b:5. The flag marks the narrow male side. Rav Ḥinena bar Shelemya reports this in the name of Rav. One might have permitted the second side because the first is permitted. The teaching rejects this. -/
namespace Talmud.CleaverSidesOnFestival
open Catalog

def words : List String := ["[ואיכא", "דמתני", "לה", "אסיפא", "אלא", "בקופיץ", "אמר", "רב", "חיננא", "בר", "שלמיא", "משמיה", "דרב", "לא", "שנו", "אלא", "בזכרות", "שלו", "אבל", "בנקבות", "שלו", "אסור", "פשיטא", "ולא", "בקרדום", "תנן", "מהו", "דתימא", "ה\"מ", "קרדום", "אבל", "קופיץ", "וקרדום", "אימא", "מגו", "דהאי", "גיסא", "שרי", "האי", "גיסא", "נמי", "שרי", "קמ\"ל:]"]

abbrev extended (oneSide otherSide : Bool) := oneSide || otherSide
abbrev taught (maleSide : Bool) := maleSide

def inPassage (p : Person) : Bool :=
  if p = «rav-chananiyah-b-shelemya» then decide ((words.drop 8).take 3 = ["חיננא", "בר", "שלמיא"]) else
  if p = «rav» then decide ((words.drop 11).take 3 = ["משמיה", "דרב", "לא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-chananiyah-b-shelemya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 9 = ["לא", "שנו", "אלא", "בזכרות", "שלו", "אבל", "בנקבות", "שלו", "אסור"]) ∧
    (taught m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-chananiyah-b-shelemya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 34).take 8 = ["מגו", "דהאי", "גיסא", "שרי", "האי", "גיסא", "נמי", "שרי"]) ∧
    (extended true o = true ∧ taught false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.CleaverSidesOnFestival
