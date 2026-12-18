import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12a:6. The flags mark a house in Jerusalem and that the occupant owns it. Jerusalem was not divided among the tribes, so houses there are not rented. Rabbi Elazar bar Tzadok adds beds. The flags mark a guest and proper conduct. Abaye: it is proper for a guest to leave the flask and the hide of his offering to his host. -/
namespace Talmud.GuestLeavesTheHideAndFlask
open Catalog

def words : List String := ["והאי", "תנא", "סבר", "ירושלים", "לא", "נתחלקה", "לשבטים", "דתניא", "אין", "משכירין", "בתים", "בירושלים", "לפי", "שאינה", "שלהן", "ר'", "אלעזר", "בר", "(צדוק)", "אומר", "אף", "לא", "מטות", "לפיכך", "עורות", "קדשים", "בעלי", "אושפזיכנין", "נוטלין", "אותן", "בזרוע", "אמר", "אביי", "שמע", "מינה", "אורח", "ארעא", "למישבק", "איניש", "גולפא", "ומשכא", "לאושפיזיה"]

abbrev mayRent (inJerusalem ownsHouse : Bool) : Bool := !inJerusalem && ownsHouse
abbrev leavesToHost (guest courteous : Bool) : Bool := guest && courteous

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 32).take 1 = ["אביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-bar-tzadok-unspecified» then decide ((words.drop 16).take 3 = ["אלעזר", "בר", "(צדוק)"]) else
  false

theorem textualCase (o : Bool) :
    (participant «rabbi-elazar-bar-tzadok-unspecified» = true) ∧
    ((inPassage «abaye» = true ∧
     (words.drop 8).take 4 = ["אין", "משכירין", "בתים", "בירושלים"]) ∧
    (mayRent true o = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (g c : Bool) :
    (participant «rabbi-elazar-bar-tzadok-unspecified» = true) ∧
    ((inPassage «abaye» = true ∧
     (words.drop 35).take 7 = ["אורח", "ארעא", "למישבק", "איניש", "גולפא", "ומשכא", "לאושפיזיה"]) ∧
    (leavesToHost g c = true → g = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> decide

end Talmud.GuestLeavesTheHideAndFlask
