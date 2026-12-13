import VerifiedTalmud.Catalog
/-! 136a:10. Counting the borrowing from day one, the only day covered by Rav Yehuda’s exemption whose successor falls outside it is day thirty. For a day in the stated exemption the possible extensions within the same period are bounded exactly by the days remaining to thirty. -/
namespace Talmud.YehudaAndTheBorrowedCloak
open Catalog

def words : List String := ["כתב", "רחמנא", "(במדבר", "טו,", "לח)", "על", "כנפי", "בגדיהם", "לדורותם", "ואלא", "כסותך", "למה", "לי", "לכדרב", "יהודה", "דאמר", "רב", "יהודה", "טלית", "שאולה", "פטורה", "מן", "הציצית", "כל", "שלשים", "יום"]

def exemptDay (day : Nat) := 1 ≤ day ∧ day ≤ 30

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 16).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 18).take 8 = ["טלית", "שאולה", "פטורה", "מן", "הציצית", "כל", "שלשים", "יום"]) ∧
    ((exemptDay d ∧ ¬ exemptDay (d+1)) ↔ d = 30) := by
  refine ⟨by decide, ?_⟩
  unfold exemptDay
  omega

theorem consequence (d k : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 20).take 6 = ["פטורה", "מן", "הציצית", "כל", "שלשים", "יום"]) ∧
    (exemptDay d → (exemptDay (d+k) ↔ k ≤ 30-d)) := by
  refine ⟨by decide, ?_⟩
  unfold exemptDay
  omega

end Talmud.YehudaAndTheBorrowedCloak
