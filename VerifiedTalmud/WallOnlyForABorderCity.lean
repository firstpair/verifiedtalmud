import VerifiedTalmud.Catalog
/-! 7b:6–7. The first flag selects Rabban Shimon ben Gamliel’s view, the second that the city is near the border, the criterion the baraita gives for him. The first tanna compels in every city. Twelve months of residence, or at once if he buys a dwelling there. -/
namespace Talmud.WallOnlyForABorderCity
open Catalog

def paragraph6 : List String := ["מתני׳", "כופין", "אותו", "לבנות", "בית", "שער", "ודלת", "לחצר", "רבן", "שמעון", "בן", "גמליאל", "אומר", "לא", "כל", "החצרות", "ראויות", "לבית", "שער", "כופין", "אותו", "לבנות", "לעיר", "חומה", "ודלתים", "ובריח", "רשב\"ג", "אומר", "לא", "כל", "העיירות", "ראויות", "לחומה"]
def paragraph7 : List String := ["כמה", "יהא", "בעיר", "ויהא", "כאנשי", "העיר", "י\"ב", "חדש", "קנה", "בה", "בית", "דירה", "הרי", "הוא", "כאנשי", "העיר", "מיד:"]

def words : List String := paragraph6 ++ paragraph7
abbrev compelled (rsbgView nearBorder : Bool) : Bool := !rsbgView || nearBorder
abbrev resident (months : Nat) (boughtHome : Bool) : Bool := boughtHome || decide (months ≥ 12)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 8).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  false

theorem textualCase (r b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 28).take 5 = ["לא", "כל", "העיירות", "ראויות", "לחומה"]) ∧
    (compelled false b = true ∧ compelled true b = b ∧ (compelled r b = false ↔ r = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 33).take 6 = ["כמה", "יהא", "בעיר", "ויהא", "כאנשי", "העיר"]) ∧
    (resident 12 false = true ∧ resident 11 false = false ∧ resident 0 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WallOnlyForABorderCity
