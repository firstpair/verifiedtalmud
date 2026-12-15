import VerifiedTalmud.Catalog
/-! 38a:1–2. They offered the omer and then ate; the flags mark that the land was settled and that the omer was offered. Before settlement the new crop is not forbidden at all, so they would not have needed the omer. -/
namespace Talmud.OmerThenEat
open Catalog

def paragraph1 : List String := ["אקרוב", "עומר", "והדר", "אכול"]
def paragraph2 : List String := ["אלא", "למ\"ד", "לאחר", "ירושה", "וישיבה", "ניכול", "לאלתר", "לא", "הוו", "צריכי"]

def words : List String := paragraph1 ++ paragraph2
abbrev newCropForbidden (settled omerOffered : Bool) : Bool := settled && !omerOffered

theorem textualCase (s : Bool) :
    ((words.drop 0).take 4 = ["אקרוב", "עומר", "והדר", "אכול"]) ∧
    (newCropForbidden s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    ((words.drop 6).take 3 = ["לאחר", "ירושה", "וישיבה"]) ∧
    (newCropForbidden false o = false ∧ newCropForbidden true false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.OmerThenEat
