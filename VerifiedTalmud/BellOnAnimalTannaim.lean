import VerifiedTalmud.Catalog
/-! 64b:17–18. Not out. Tannaitic dispute. -/
namespace Talmud.BellOnAnimalTannaim
open Catalog

def paragraph17 : List String := ["תנן", "ולא", "בזוג", "אע\"פ", "שפקוק", "ותניא", "אידך", "פוקק", "לה", "זוג", "בצוארה", "ומטייל", "עמה", "בחצר"]
def paragraph18 : List String := ["תנאי", "היא", "דתניא"]

def words : List String := paragraph17 ++ paragraph18
abbrev disputed4909 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["ולא", "בזוג", "אע\"פ", "שפקוק"]) ∧
    (disputed4909 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 3 = ["תנאי", "היא", "דתניא"]) ∧
    (disputed4909 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BellOnAnimalTannaim
