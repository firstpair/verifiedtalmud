import VerifiedTalmud.Catalog
/-! 78b:15–16. The first flag marks the bill in her hand, the second that the husband can still pull it back to himself. Rav Ḥisda: if he can, she is not divorced; if not, she is. The first flag marks delivery, the second a connection that still gives the husband hold of the bill. Divorce requires severance, which is lacking while the connection remains. -/
namespace Talmud.BillHeldByAString
open Catalog

def paragraph15 : List String := ["אמר", "רב", "חסדא", "גט", "בידה", "ומשיחה", "בידו", "אם", "יכול", "לנתקו", "ולהביאו", "אצלו", "אינה", "מגורשת", "ואם", "לאו", "מגורשת"]
def paragraph16 : List String := ["מאי", "טעמא", "בעינן", "כריתות", "וליכא"]

def words : List String := paragraph15 ++ paragraph16
abbrev divorcedByString (inHerHand husbandCanPull : Bool) := inHerHand && !husbandCanPull
abbrev severance (delivered connectionRemains : Bool) := delivered && !connectionRemains

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 7).take 7 = ["אם", "יכול", "לנתקו", "ולהביאו", "אצלו", "אינה", "מגורשת"]) ∧
    (divorcedByString true true = false ∧ divorcedByString true false = true ∧ divorcedByString false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 19).take 3 = ["בעינן", "כריתות", "וליכא"]) ∧
    (severance true true = false ∧ severance true false = true ∧ severance false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BillHeldByAString
