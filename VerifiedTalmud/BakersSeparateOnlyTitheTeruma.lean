import VerifiedTalmud.Catalog
/-! 8b:8–9. Teruma of tithe and challah. Not required. -/
namespace Talmud.BakersSeparateOnlyTitheTeruma
open Catalog

def paragraph8 : List String := ["תנן", "התם", "הנחתומין", "לא", "חייבו", "אותן", "חכמים", "להפריש", "אלא", "תרומת", "מעשר", "וחלה"]
def paragraph9 : List String := ["בשלמא", "תרומה", "גדולה", "לא", "דתניא"]

def words : List String := paragraph8 ++ paragraph9
abbrev greatTeruma4474 : Bool := false

theorem textualCase  :
    ((words.drop 3).take 9 = ["לא", "חייבו", "אותן", "חכמים", "להפריש", "אלא", "תרומת", "מעשר", "וחלה"]) ∧
    (greatTeruma4474 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["בשלמא", "תרומה", "גדולה", "לא"]) ∧
    (greatTeruma4474 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BakersSeparateOnlyTitheTeruma
