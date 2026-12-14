import VerifiedTalmud.Catalog
/-! 12a:1–2. A sealed house keeps the four cubits before its entrance; if its doorposts were broken out, it has none. The first flag marks a sealed entrance, the second broken doorposts. A sealed house does not defile all around it; once its doorposts are broken out it does. -/
namespace Talmud.SealedHouseAndItsFourCubits
open Catalog

def paragraph1 : List String := ["בית", "סתום", "יש", "לו", "ד'", "אמות", "פרץ", "את", "פצימיו", "אין", "לו", "ד'", "אמות"]
def paragraph2 : List String := ["(קבר", "שפתחו", "סתום", "אינו", "מטמא", "כל", "סביביו", "פרץ", "את", "פצימיו", "וסתמו", "מטמא", "כל", "סביביו)", "בית", "סתום", "אינו", "מטמא", "כל", "סביביו", "פרץ", "את", "פצימיו", "מטמא", "כל", "סביביו"]

def words : List String := paragraph1 ++ paragraph2
abbrev fourCubits (sealed brokeDoorposts : Bool) : Nat := if brokeDoorposts then 0 else 4
abbrev defilesAround (brokeDoorposts : Bool) : Bool := brokeDoorposts

theorem textualCase  :
    ((words.drop 0).take 4 = ["בית", "סתום", "יש", "לו"]) ∧
    (fourCubits true false = 4 ∧ fourCubits true true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 6 = ["בית", "סתום", "אינו", "מטמא", "כל", "סביביו"]) ∧
    (defilesAround false = false ∧ defilesAround true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SealedHouseAndItsFourCubits
