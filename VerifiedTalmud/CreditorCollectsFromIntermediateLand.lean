import VerifiedTalmud.Catalog
/-! 49b:4–5. Grades: 0 inferior, 1 intermediate, 2 superior. Collecting from superior land would tempt one to lend in order to seize a fine field; the creditor collects from the intermediate grade. Collection from inferior land would lock the door before borrowers, since lenders would not lend. Only intermediate land is neither tempting nor deterring. -/
namespace Talmud.CreditorCollectsFromIntermediateLand
open Catalog

def paragraph4 : List String := ["מפני", "מה", "אמרו", "בעל", "חוב", "בבינונית", "כדי", "שלא", "יראה", "אדם", "לחבירו", "שדה", "נאה", "ודירה", "נאה", "ויאמר", "אקפוץ", "ואלונו", "כדי", "שאגבנו", "בחובי", "לפיכך", "אמרו", "בע\"ח", "בבינונית"]
def paragraph5 : List String := ["אלא", "מעתה", "יהא", "בזיבורית", "א\"כ", "אתה", "נועל", "דלת", "בפני", "לווין"]

def words : List String := paragraph4 ++ paragraph5
abbrev grade (creditor : Bool) : Nat := if creditor then 1 else 0
abbrev tempting (g : Nat) : Bool := decide (2 ≤ g)
abbrev lendersWilling (g : Nat) : Bool := decide (1 ≤ g)

theorem textualCase  :
    ((words.drop 0).take 6 = ["מפני", "מה", "אמרו", "בעל", "חוב", "בבינונית"]) ∧
    (grade true = 1 ∧ tempting (grade true) = false ∧ tempting 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 6 = ["א\"כ", "אתה", "נועל", "דלת", "בפני", "לווין"]) ∧
    (lendersWilling 0 = false ∧ lendersWilling 1 = true ∧ tempting 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CreditorCollectsFromIntermediateLand
