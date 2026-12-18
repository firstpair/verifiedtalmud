import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 13a:5–6. Apply the fenugreek example proposed in support of Abaye. Isolate the base rather than a rate. -/
namespace Talmud.FenugreekBase
open Catalog

def base (p : Person) (seeds stalks : Nat) := if p = «abaye» then seeds else seeds+stalks
def attribution6 : List String := ["לימא", "מסייע", "ליה", "מי", "שהיו", "לו", "חבילי", "תלתן", "של", "טבל", "הרי", "זה", "כותש", "ומחשב", "כמה", "זרע", "יש", "בהם", "ומפריש", "על", "הזרע", "ואינו", "מפריש", "על", "העץ", "מאי", "לאו", "רבי", "יוסי", "בר'", "יהודה", "היא", "דאמר", "התם", "לא", "טבלא", "הכא", "טבלא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((attribution6.drop 27).take 4 = ["רבי", "יוסי", "בר'", "יהודה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution6.drop 29).take 2 = ["בר'", "יהודה"]) else
  false

theorem additive (s t u v : Nat) : (participant «rabbi-yose-b-yehudah» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (base «abaye» (s+t) (u+v) = base «abaye» s u + base «abaye» t v) := by
  refine ⟨by decide, ?_⟩
  simp [base]
theorem indistinct (n : Nat) (h : n > 1) :
    (participant «rabbi-yose-b-yehudah» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (∃ a b c d, a+b = n ∧ c+d = n ∧ a > 0 ∧ c > 0 ∧ base «abaye» a b ≠ base «abaye» c d) := by
  refine ⟨by decide, ?_⟩
  exact ⟨1,n-1,n,0,by omega,by omega,by omega,by omega,by simp [base]; omega⟩

end Talmud.FenugreekBase
