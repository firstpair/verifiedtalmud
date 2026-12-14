import VerifiedTalmud.Catalog
/-! 98b:15–16. Distances are whole cubits. A true flag marks the view of the Rabbis, who permit. Rav Ḥinnana bar Shelemya is linked to the catalog’s Rav Ḥananya bar Shelemya. -/
namespace Talmud.SpittleAndCarrying
open Catalog

def paragraph15 : List String := ["רבי", "יהודה", "אומר", "אף", "משנתלש", "רוקו", "בפיו", "לא", "יהלך", "ארבע", "אמות", "עד", "שירוק:"]
def paragraph16 : List String := ["גמ׳", "מתני", "ליה", "רב", "חיננא", "בר", "שלמיא", "לחייא", "בר", "רב", "קמיה", "דרב", "לא", "יעמוד", "אדם", "ברה\"י", "ומטלטל", "ברה\"ר", "אמר", "ליה", "שבקת", "רבנן", "ועבדת", "כר\"מ"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayWalk (cubits : Nat) : Bool := decide (cubits < 4)
abbrev taughtForbidden (followsRabbis : Bool) := !followsRabbis

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rav-chananiyah-b-shelemya» then decide ((words.drop 17).take 3 = ["חיננא", "בר", "שלמיא"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 20).take 3 = ["לחייא", "בר", "רב"]) else
  if p = «rav» then decide ((words.drop 23).take 2 = ["קמיה", "דרב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-chananiyah-b-shelemya» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 6 = ["לא", "יהלך", "ארבע", "אמות", "עד", "שירוק:"]) ∧
    (mayWalk 3 = true ∧ mayWalk 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-chananiyah-b-shelemya» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 3 = ["לא", "יעמוד", "אדם"] ∧
     (words.drop 33).take 3 = ["שבקת", "רבנן", "ועבדת"]) ∧
    (taughtForbidden r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SpittleAndCarrying
