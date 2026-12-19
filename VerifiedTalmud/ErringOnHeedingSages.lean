import VerifiedTalmud.Catalog
/-! 2b:6. Knew prohibited but erred on obligation to obey. Same error explains liability. -/
namespace Talmud.ErringOnHeedingSages
open Catalog

def words : List String := ["אלא", "היכי", "משכחת", "לה", "כגון", "דידע", "דאסור", "וקא", "טעי", "במצוה", "לשמוע", "דברי", "חכמי'", "לדידי", "נמי", "דטעו", "במצוה", "לשמוע", "דברי", "חכמי':"]

abbrev unwitting4445 (knewProhibited erredOnHeeding : Bool) : Bool := knewProhibited && erredOnHeeding

theorem textualCase  :
    ((words.drop 5).take 8 = ["דידע", "דאסור", "וקא", "טעי", "במצוה", "לשמוע", "דברי", "חכמי'"]) ∧
    (unwitting4445 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["לדידי", "נמי", "דטעו", "במצוה", "לשמוע", "דברי", "חכמי':"]) ∧
    (unwitting4445 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ErringOnHeedingSages
