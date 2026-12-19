import VerifiedTalmud.Catalog
/-! 136a:9. The singular would suggest sole ownership for fringes. The plural verse at 136a:10 restores partnership. The two readings agree for a sole owner. Rav Yehuda applies the term to a borrowed cloak. Count days beginning with one. The stated exemption covers day thirty and supplies no basis for extending it. -/
namespace Talmud.PossessivesAndBorrowedGarments
open Catalog

def words : List String := ["ציצית", "אע\"ג", "דכתב", "רחמנא", "(דברים", "כב,", "יב)", "כסותך", "דידך", "אין", "דשותפות", "לא"]

def context136ap10 : List String := ["כתב", "רחמנא", "(במדבר", "טו,", "לח)", "על", "כנפי", "בגדיהם", "לדורותם", "ואלא", "כסותך", "למה", "לי", "לכדרב", "יהודה", "דאמר", "רב", "יהודה", "טלית", "שאולה", "פטורה", "מן", "הציצית", "כל", "שלשים", "יום"]
def included (sole shared plural : Bool) := sole || (shared && plural)
def exempt (borrowed : Bool) (day : Nat) := borrowed = true ∧ 1 ≤ day ∧ day ≤ 30
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context136ap10.drop 15).take 3 = ["דאמר", "רב", "יהודה"]) else
  false

theorem textualCase (own joint : Bool) :
    ((words.drop 0).take 1 = ["ציצית"] ∧
     (words.drop 7).take 5 = ["כסותך", "דידך", "אין", "דשותפות", "לא"]) ∧
    (((context136ap10.drop 5).take 4 = ["על", "כנפי", "בגדיהם", "לדורותם"]) ∧ (included own joint true ≠ included own joint false ↔ own = false ∧ joint = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases own <;> cases joint <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 1 = ["כסותך"]) ∧
    (((context136ap10.drop 18).take 8 = ["טלית", "שאולה", "פטורה", "מן", "הציצית", "כל", "שלשים", "יום"]) ∧ (exempt true 30 ∧ (exempt true (30+n) ↔ n = 0) ∧ ¬ exempt false n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [exempt]
  omega

end Talmud.PossessivesAndBorrowedGarments
