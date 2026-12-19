import VerifiedTalmud.Catalog
/-! 20b:9. Guard yourself. No thoughts by day. -/
namespace Talmud.GuardAgainstEvilThoughts
open Catalog

def words : List String := ["ת\"ר", "(דברים", "כג,", "י)", "ונשמרת", "מכל", "דבר", "רע", "שלא", "יהרהר", "אדם", "ביום", "ויבוא", "לידי", "טומאה", "בלילה"]

abbrev guard3711 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 4 = ["ונשמרת", "מכל", "דבר", "רע"]) ∧
    (guard3711 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 8 = ["שלא", "יהרהר", "אדם", "ביום", "ויבוא", "לידי", "טומאה", "בלילה"]) ∧
    (guard3711 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuardAgainstEvilThoughts
