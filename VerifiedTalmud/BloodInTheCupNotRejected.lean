import VerifiedTalmud.Catalog
/-! 34b:15–17. The first flag records that the remedy is in the priest’s power; the second that the authority accepts rejection at all. Whatever is in his power is not rejected. Rav Shaya, who supports Rav Ashi, has no catalog entry. The flags record that the blood was spilled and that the scapegoat died. Either loss rejects the partner, so the pair stands only when neither happened. -/
namespace Talmud.BloodInTheCupNotRejected
open Catalog

def paragraph15 : List String := ["דתניא", "חנן", "המצרי", "אומר", "אפי'", "דם", "בכוס", "מביא", "חבירו", "ומזווג", "לו"]
def paragraph16 : List String := ["רב", "אשי", "אמר", "כל", "שבידו", "לא", "הוי", "דחוי"]
def paragraph17 : List String := ["אמר", "רב", "שייא", "כוותיה", "דרב", "אשי", "מסתברא", "מאן", "שמעת", "ליה", "דאית", "ליה", "דחויין", "רבי", "יהודה", "דתנן", "ועוד", "אמר", "רבי", "יהודה", "נשפך", "הדם", "ימות", "המשתלח", "מת", "המשתלח", "ישפך", "הדם"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev rejected (inHisPower holdsRejection : Bool) := holdsRejection && !inHisPower
abbrev partnerStands (bloodSpilled goatDied : Bool) := !bloodSpilled && !goatDied

def inPassage (p : Person) : Bool :=
  if p = «chanan-the-egyptian» then decide ((words.drop 1).take 2 = ["חנן", "המצרי"]) else
  if p = «rav-ashi» then decide ((words.drop 11).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 4 = ["אמר", "רבי", "יהודה", "נשפך"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «chanan-the-egyptian» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 5 = ["כל", "שבידו", "לא", "הוי", "דחוי"]) ∧
    (rejected true h = false ∧ (rejected false h = true ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s d : Bool) :
    (inPassage «chanan-the-egyptian» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 39).take 8 = ["נשפך", "הדם", "ימות", "המשתלח", "מת", "המשתלח", "ישפך", "הדם"]) ∧
    (partnerStands s d = true ↔ s = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.BloodInTheCupNotRejected
