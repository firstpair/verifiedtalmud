import VerifiedTalmud.Catalog
/-! 21a:3–4. Two: it lets gentiles encamp in the land, and it releases the produce from tithes. The first flag marks that the mezuza is the resident’s duty, the second that the house is rented out. Rav Mesharshiya answers that the mezuza binds whoever lives there, not the house, so renting releases nothing. -/
namespace Talmud.MezuzaIsTheResidentsDuty
open Catalog

def paragraph3 : List String := ["גמ׳", "מאי", "אין", "צריך", "לומר", "שדות", "אילימא", "משום", "דאית", "בה", "תרתי", "חדא", "חניית", "קרקע", "וחדא", "דקא", "מפקע", "לה", "ממעשר"]
def paragraph4 : List String := ["אי", "הכי", "בתים", "נמי", "איכא", "תרתי", "חדא", "חניית", "קרקע", "וחדא", "דקא", "מפקע", "לה", "ממזוזה", "אמר", "רב", "משרשיא", "מזוזה", "חובת", "הדר", "הוא:"]

def words : List String := paragraph3 ++ paragraph4
abbrev problems (encamping exemption : Nat) : Nat := encamping + exemption
abbrev mezuzaReleased (residentsDuty rented : Bool) : Bool := rented && !residentsDuty

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 34).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase (e : Nat) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 11).take 8 = ["חדא", "חניית", "קרקע", "וחדא", "דקא", "מפקע", "לה", "ממעשר"]) ∧
    (e = 1 → problems 1 e = 2) := by
  refine ⟨by decide, ?_⟩
  unfold problems
  omega

theorem consequence (r : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 36).take 4 = ["מזוזה", "חובת", "הדר", "הוא:"]) ∧
    (mezuzaReleased true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MezuzaIsTheResidentsDuty
