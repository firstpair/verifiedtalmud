import VerifiedTalmud.Catalog
/-! 24a:10. The second coordinate records earthly sanctification. The aligned reading names Elazar son of Tzadok, whose two catalog entries are unresolved here. The first coordinate records prior heavenly sanctification. Only the late case is specified by this clause. -/
namespace Talmud.HeavenAndTheLateMoon
open Catalog

def words : List String := ["ר\"א", "בר'", "צדוק", "אומר", "אם", "לא", "נראה", "בזמנו", "אין", "מקדשין", "אותו", "שכבר", "קידשוהו", "שמים:"]

abbrev lateCase (seenOnTime : Bool) := if seenOnTime then none else some (true,false)

theorem textualCase  :
    ((words.drop 4).take 7 = ["אם", "לא", "נראה", "בזמנו", "אין", "מקדשין", "אותו"]) ∧
    ((lateCase false).map Prod.snd = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["שכבר", "קידשוהו", "שמים:"]) ∧
    (lateCase false = some (true,false) ∧ lateCase true = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeavenAndTheLateMoon
