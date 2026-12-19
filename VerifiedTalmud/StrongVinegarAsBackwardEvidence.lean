import VerifiedTalmud.Catalog
/-! 96a:8. In the southern report of Rabbi Yehoshua ben Levi, strong vinegar at inspection requires three elapsed days of sourness. Whole-day offsets begin at zero. Count the first three days and the last three before inspection on a zero-based timeline. Six days keep definite wine and definite vinegar separate. Shorter intervals require care with both premises. -/
namespace Talmud.StrongVinegarAsBackwardEvidence
open Catalog

def words : List String := ["כגון", "דאשתכח", "חלא", "סיפתקא", "דאי", "לאו", "דעקר", "תלתא", "יומי", "לא", "הוה", "משתכח", "חלא", "סיפתקא"]

def context96ap6 : List String := ["דרומאי", "מתנו", "משמיה", "דר'", "יהושע", "בן", "לוי", "ראשונים", "ודאי", "יין", "אחרונים", "ודאי", "חומץ", "אמצעיים", "ספק"]
def compatible (firstVinegar inspection : Nat) := firstVinegar + 3 ≤ inspection
def zones (d total : Nat) := d < 3 ∧ total ≤ d + 3
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((context96ap6.drop 3).take 4 = ["דר'", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase (start seen : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 4 = ["כגון", "דאשתכח", "חלא", "סיפתקא"] ∧
     (words.drop 4).take 10 = ["דאי", "לאו", "דעקר", "תלתא", "יומי", "לא", "הוה", "משתכח", "חלא", "סיפתקא"]) ∧
    (((context96ap6.drop 7).take 8 = ["ראשונים", "ודאי", "יין", "אחרונים", "ודאי", "חומץ", "אמצעיים", "ספק"]) ∧ (3 ≤ seen → (compatible start seen ↔ start ≤ seen - 3))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold compatible
  omega

theorem consequence (n d : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 2).take 2 = ["חלא", "סיפתקא"]) ∧
    (((context96ap6.drop 7).take 8 = ["ראשונים", "ודאי", "יין", "אחרונים", "ודאי", "חומץ", "אמצעיים", "ספק"]) ∧ ((6 ≤ n → ¬ zones d n) ∧ (3 ≤ n → n < 6 → zones 2 n))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold zones
  omega

end Talmud.StrongVinegarAsBackwardEvidence
