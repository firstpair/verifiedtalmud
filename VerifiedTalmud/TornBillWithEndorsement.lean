import VerifiedTalmud.Catalog
/-! 89b:14–15. The flag records whether the court tore the bill after the first collection. The second flag records the court’s note on its back that it was torn only to prevent a second collection. -/
namespace Talmud.TornBillWithEndorsement
open Catalog

def paragraph14 : List String := ["א\"ל", "רב", "נחמן", "לרב", "הונא", "לרב", "דאמר", "גט", "גובה", "עיקר", "ליחוש", "דלמא", "מפקא", "גיטא", "בהאי", "בי", "דינא", "וגביא", "והדרא", "מפקא", "בבי", "דינא", "אחרינא", "וגביא", "וכי", "תימא", "דקרעינן", "ליה", "אמרה", "בעינא", "לאנסובי", "ביה"]
def paragraph15 : List String := ["דקרעינן", "ליה", "וכתבינן", "אגביה", "גיטא", "דנן", "קרענוהי", "לאו", "משום", "דגיטא", "פסול", "הוא", "אלא", "דלא", "תיהדר", "ותיגבי", "ביה", "זמנא", "אחרינא:"]

def words : List String := paragraph14 ++ paragraph15
abbrev collectsAgain (torn : Bool) := !torn
abbrev provesDivorce (torn endorsed : Bool) := !torn || endorsed

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "לרב", "הונא"]) else
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["לרב", "הונא"]) else
  if p = «rav» then decide ((words.drop 5).take 2 = ["לרב", "דאמר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 8 = ["ליחוש", "דלמא", "מפקא", "גיטא", "בהאי", "בי", "דינא", "וגביא"]) ∧
    (collectsAgain t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 32).take 4 = ["דקרעינן", "ליה", "וכתבינן", "אגביה"]) ∧
    (provesDivorce true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TornBillWithEndorsement
