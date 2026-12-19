import VerifiedTalmud.Catalog
/-! 98a:1. No. As peace offering. -/
namespace Talmud.PassoverOfferHeirAsPeace
open Catalog

def words : List String := ["המפריש", "פסחו", "ומת", "לא", "יביאנו", "בנו", "אחריו", "לשם", "פסח", "אלא", "לשם", "שלמים:"]

abbrev asPassover4221 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 9 = ["המפריש", "פסחו", "ומת", "לא", "יביאנו", "בנו", "אחריו", "לשם", "פסח"]) ∧
    (asPassover4221 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["אלא", "לשם", "שלמים:"]) ∧
    (asPassover4221 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PassoverOfferHeirAsPeace
