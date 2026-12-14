import VerifiedTalmud.Catalog
/-! 21b:4–5. Count in kav. Rescue requires looking at her. The foolish pietist refuses to look. -/
namespace Talmud.FoolishPietist
open Catalog

def paragraph4 : List String := ["רבי", "יהושע", "אומר", "רוצה", "אשה", "וכו'", "מאי", "קאמר", "הכי", "קאמר", "רוצה", "אשה", "בקב", "ותיפלות", "עמו", "מתשעת", "קבין", "ופרישות"]
def paragraph5 : List String := ["הוא", "היה", "אומר", "חסיד", "שוטה", "כו'", "היכי", "דמי", "חסיד", "שוטה", "כגון", "דקא", "טבעה", "איתתא", "בנהרא", "ואמר", "לאו", "אורח", "ארעא", "לאיסתכולי", "בה", "ואצולה"]

def words : List String := paragraph4 ++ paragraph5
abbrev rescued (looks : Bool) := looks

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 1 = ["יהושע"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 12).take 6 = ["בקב", "ותיפלות", "עמו", "מתשעת", "קבין", "ופרישות"]) ∧
    (a = 1 → b = 9 → a < b ∧ b - a = 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 34).take 6 = ["לאו", "אורח", "ארעא", "לאיסתכולי", "בה", "ואצולה"]) ∧
    (rescued l = false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FoolishPietist
