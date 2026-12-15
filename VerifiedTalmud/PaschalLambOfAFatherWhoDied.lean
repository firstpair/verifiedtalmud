import VerifiedTalmud.Catalog
/-! 98a:4. The flag says the son was registered with his father; then as a Paschal lamb, otherwise as a peace offering. Vows and gift offerings are not offered on a Festival, so on the sixteenth of Nisan, not the fifteenth. -/
namespace Talmud.PaschalLambOfAFatherWhoDied
open Catalog

def words : List String := ["המפריש", "פסחו", "וכו':", "ת\"ר", "המפריש", "את", "פסחו", "ומת", "אם", "בנו", "ממונה", "עמו", "יביאנו", "לשום", "פסח", "אין", "בנו", "ממונה", "עמו", "יביאנו", "לשום", "שלמים", "לששה", "עשר", "לי\"ו", "אין", "לט\"ו", "לא", "קא", "סבר", "נדרים", "ונדבות", "אין", "קריבין", "בי\"ט"]

abbrev broughtAsPesach (sonRegistered : Bool) : Bool := sonRegistered
abbrev peaceOfferingDay (day : Nat) : Bool := day == 16

theorem textualCase (a : Bool) :
    ((words.drop 8).take 7 = ["אם", "בנו", "ממונה", "עמו", "יביאנו", "לשום", "פסח"]) ∧
    (broughtAsPesach a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 22).take 6 = ["לששה", "עשר", "לי\"ו", "אין", "לט\"ו", "לא"]) ∧
    (peaceOfferingDay 16 = true ∧ peaceOfferingDay 15 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaschalLambOfAFatherWhoDied
