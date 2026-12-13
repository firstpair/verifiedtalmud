import VerifiedTalmud.Catalog
/-! 90a:9. In whole cubits, stating a minimum of one cubit by one cubit and requiring room for Rav Yosef’s square crow guard give the same test. Whatever the length of the piece, a width below one cubit prevents it from meeting the stated dimensions. -/
namespace Talmud.IronForTheCrowGuard
open Catalog

def words : List String := ["ת\"ר", "האומר", "הרי", "עלי", "ברזל", "אחרים", "אומרים", "לא", "יפחות", "מאמה", "על", "אמה", "למאי", "חזיא", "אמר", "רב", "יוסף", "*לכלייא", "עורב", "ואיכא", "דאמרי", "אחרים", "אומרים", "לא", "יפחות", "מכלייא", "עורב", "וכמה", "אמר", "רב", "יוסף", "אמה", "על", "אמה", "נחשת", "לא", "יפחות", "ממעה", "כסף", "תניא", "רבי", "אליעזר", "אומר", "לא", "יפחות", "מצינורא", "קטנה", "של", "נחשת", "למאי", "חזיא", "אמר", "אביי", "שמחטטין", "בה", "את", "הפתילות", "ומקנחין", "הנרות:"]

def sizeRule (width length : Nat) := 1 ≤ width ∧ 1 ≤ length
def fitsGuard (width length : Nat) := 0 < min width length

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 15).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (w l : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 5 = ["לא", "יפחות", "מאמה", "על", "אמה"] ∧
     (words.drop 23).take 11 = ["לא", "יפחות", "מכלייא", "עורב", "וכמה", "אמר", "רב", "יוסף", "אמה", "על", "אמה"]) ∧
    (sizeRule w l ↔ fitsGuard w l) := by
  refine ⟨by decide, ?_⟩
  unfold sizeRule fitsGuard
  omega

theorem consequence (w l : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 5 = ["לא", "יפחות", "מאמה", "על", "אמה"]) ∧
    (w < 1 → ¬ sizeRule w l) := by
  refine ⟨by decide, ?_⟩
  unfold sizeRule
  omega

end Talmud.IronForTheCrowGuard
