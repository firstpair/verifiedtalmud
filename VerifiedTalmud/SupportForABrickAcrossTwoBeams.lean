import VerifiedTalmud.Catalog
import VerifiedTalmud.ChangingTheFloorAndBringingWallsNear
/-! 22b:1, 22b:2–3. Reuse the strict gap test, here in handbreadths throughout. Compare the first three-handbreadth bound with Rabban Shimon ben Gamliel’s four. For integral measurements they separate at a single value. Model the span the brick must cover after accounting for its support at each end. Assume the beams are level or accepted as aligned. Width supplies one handbreadth, length three. -/
namespace Talmud.SupportForABrickAcrossTwoBeams
open Catalog

def paragraph1 : List String := ["פחות", "מארבעה", "אין", "צריך", "להביא", "קורה", "אחרת", "ארבעה", "צריך", "להביא", "קורה", "אחרת"]
def paragraph2 : List String := ["וכן", "שתי", "קורות", "המתאימות", "לא", "בזו", "כדי", "לקבל", "אריח", "ולא", "בזו", "כדי", "לקבל", "אריח", "אם", "מקבלות", "אריח", "לרחבו", "טפח", "אין", "צריך", "להביא", "קורה", "אחרת", "ואם", "לאו", "צריך", "להביא", "קורה", "אחרת"]
def paragraph3 : List String := ["רשב\"ג", "אומר", "אם", "מקבלות", "אריח", "לארכו", "שלשה", "טפחים", "אין", "צריך", "להביא", "קורה", "אחרת", "ואם", "לאו", "צריך", "להביא", "קורה", "אחרת"]
def context22ap10 : List String := ["רבן", "שמעון", "בן", "גמליאל", "אומר"]
def context22ap9 : List String := ["והא", "תניא", "קורה", "היוצאה", "מכותל", "זה", "ואינה", "נוגעת", "בכותל", "זה", "וכן", "שתי", "קורות", "אחת", "יוצאה", "מכותל", "זה", "ואחת", "יוצאה", "מכותל", "זה", "ואינן", "נוגעות", "זו", "בזו", "פחות", "משלשה", "אינו", "צריך", "להביא", "קורה", "אחרת", "שלשה", "צריך", "להביא", "קורה", "אחרת"]
def context22bp4 : List String := ["היו", "אחת", "למעלה", "ואחת", "למטה", "רבי", "יוסי", "בר'", "יהודה", "אומר", "רואין", "העליונה", "כאילו", "היא", "למטה", "ואת", "התחתונה", "כאילו", "היא", "למעלה", "ובלבד", "שלא", "תהא", "עליונה", "למעלה", "מעשרים", "אמה", "והתחתונה", "למטה", "מעשרה", "הא", "זה", "וזה", "בתוך", "עשרים", "אמרינן", "חבוט", "רמי", "אע\"ג", "דלית", "ביה", "טפח"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3

open ChangingTheFloorAndBringingWallsNear
def holds (space size : Nat) := decide (space ≤ size)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context22ap10.drop 0).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  false

theorem oneInterval (g : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context22ap9.drop 25).take 7 = ["פחות", "משלשה", "אינו", "צריך", "להביא", "קורה", "אחרת"] ∧
     (words.drop 0).take 12 = ["פחות", "מארבעה", "אין", "צריך", "להביא", "קורה", "אחרת", "ארבעה", "צריך", "להביא", "קורה", "אחרת"]) ∧
    (near g 3 ≠ near g 4 ↔ g = 3) := by
  refine ⟨by decide, ?_⟩
  by_cases h : g < 3 <;> by_cases j : g < 4 <;> simp [near,h,j] <;> omega

theorem orientation (s : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context22bp4.drop 10).take 5 = ["רואין", "העליונה", "כאילו", "היא", "למטה"] ∧
     (words.drop 26).take 5 = ["אם", "מקבלות", "אריח", "לרחבו", "טפח"] ∧
     (words.drop 44).take 6 = ["אם", "מקבלות", "אריח", "לארכו", "שלשה", "טפחים"]) ∧
    (holds s 1 ≠ holds s 3 ↔ 1 < s ∧ s ≤ 3) := by
  refine ⟨by decide, ?_⟩
  by_cases h : s ≤ 1 <;> by_cases j : s ≤ 3 <;> simp [holds,h,j] <;> omega

end Talmud.SupportForABrickAcrossTwoBeams
