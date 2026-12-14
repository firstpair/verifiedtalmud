import VerifiedTalmud.Catalog
/-! 72a:14–15. Assume for this comparison that a connection by a stream entails connection in a pool. The two proposed contrasting inferences would violate that premise. Exhibit two consistent assignments for wine with the same pooled result and opposite results for a stream, leaving the cited purity rules fixed. -/
namespace Talmud.NahmanLiquidConnection
open Catalog

def paragraph14 : List String := ["אמר", "רב", "הונא", "נצוק", "וקטפרס", "ומשקה", "טופח", "חיבור", "לענין", "יין", "נסך"]
def paragraph15 : List String := ["אמר", "ליה", "רב", "נחמן", "לרב", "הונא", "מנא", "לך", "הא", "אילימא", "מדתנן", "הנצוק", "והקטפרס", "ומשקה", "טופח", "אינו", "חיבור", "לא", "לטומאה", "ולא", "לטהרה", "לטומאה", "ולטהרה", "הוא", "דלא", "הוי", "חיבור", "הא", "לענין", "יין", "נסך", "הוי", "חיבור", "אימא", "סיפא", "האשבורן", "חיבור", "לטומאה", "ולטהרה", "לטומאה", "ולטהרה", "הוא", "דהוי", "חיבור", "הא", "לענין", "יין", "נסך", "לא", "הוי", "חיבור", "אלא", "מהא", "ליכא", "למשמע", "מינה"]

def words : List String := paragraph14 ++ paragraph15
abbrev respectsPooling (flow pool : Bool) := !flow || pool

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 1 = ["הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 14).take 1 = ["נחמן"]) else
  false

theorem textualCase (f p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 11 = ["אמר", "רב", "הונא", "נצוק", "וקטפרס", "ומשקה", "טופח", "חיבור", "לענין", "יין", "נסך"] ∧
     (words.drop 55).take 7 = ["הא", "לענין", "יין", "נסך", "לא", "הוי", "חיבור"]) ∧
    (respectsPooling f p = false ↔ f = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 46).take 4 = ["האשבורן", "חיבור", "לטומאה", "ולטהרה"] ∧
     (words.drop 62).take 5 = ["אלא", "מהא", "ליכא", "למשמע", "מינה"]) ∧
    (∃ p, respectsPooling true p = true ∧ respectsPooling false p = true) := by
  refine ⟨by decide, ?_⟩
  exact ⟨true,rfl,rfl⟩

end Talmud.NahmanLiquidConnection
