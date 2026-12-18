import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 82b:2. Shmuel endorses Abba Shaul’s limited permission. For an eligible tool only, model rental credits in whole units with no extra charges. The comparison with wear assumes the rental income exceeds depreciation. No numerical test of eligibility is inferred. -/
namespace Talmud.RentalCredit
open Catalog

def balance (p : Person) (debt : Nat) (rents : List Nat) : Nat :=
  if p = «abba-shaul» then rents.foldl (fun x y => x - y) debt else debt
def attribution2 : List String := ["אבא", "שאול", "אומר", "מותר", "לאדם", "להשכיר", "משכונו", "של", "עני", "להיות", "פוחת", "והולך:", "אמר", "רב", "חנן", "בר", "אמי", "אמר", "שמואל", "הלכה", "כאבא", "שאול", "ואף", "אבא", "שאול", "לא", "אמר", "אלא", "במרא", "ופסל", "וקרדום", "הואיל", "ונפיש", "אגרייהו", "וזוטר", "פחתייהו:"]

def participant (p : Person) : Bool :=
  if p = «rav-hanan-b-ami» then decide ((attribution2.drop 13).take 4 = ["רב", "חנן", "בר", "אמי"]) else
  if p = «shmuel-(amora)» then decide ((attribution2.drop 18).take 1 = ["שמואל"]) else
  false

theorem credit (d : Nat) (xs : List Nat) : (participant «rav-hanan-b-ami» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (balance «abba-shaul» d xs = d - xs.sum) := by
  refine ⟨by decide, ?_⟩
  simp only [balance, ite_true]
  induction xs generalizing d with
  | nil => simp
  | cons a xs ih => simp only [List.foldl_cons, ih, Nat.sub_sub, List.sum_cons]
theorem discharge (d : Nat) (xs : List Nat) : (participant «rav-hanan-b-ami» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (balance «abba-shaul» d xs = 0 ↔ d ≤ xs.sum) := by
  refine ⟨by decide, ?_⟩
  rw [(credit d _).2]; omega
theorem benefit (d rent wear : Nat) (h : wear < rent) (cap : rent ≤ d) :
    (participant «rav-hanan-b-ami» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (balance «abba-shaul» d [rent] + wear < d) := by
  refine ⟨by decide, ?_⟩
  rw [(credit d _).2]; simp; omega

end Talmud.RentalCredit
