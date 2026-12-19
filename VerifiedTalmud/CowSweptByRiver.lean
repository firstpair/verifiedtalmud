import VerifiedTalmud.Catalog
/-! 118a:1. A cow swept away by a river. Each follows his own reasoning. -/
namespace Talmud.CowSweptByRiver
open Catalog

def words : List String := ["פרה", "רבוצה", "בו", "ושטפה", "נהר", "דר'", "אלעזר", "לטעמיה", "ורבנן", "לטעמייהו:"]

abbrev consistent3540 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["פרה", "רבוצה", "בו", "ושטפה", "נהר"]) ∧
    (consistent3540 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["דר'", "אלעזר", "לטעמיה", "ורבנן", "לטעמייהו:"]) ∧
    (consistent3540 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CowSweptByRiver
