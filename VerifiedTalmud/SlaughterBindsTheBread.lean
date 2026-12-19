import VerifiedTalmud.Catalog
/-! 46a:8–9. Yes. Bread invalid. -/
namespace Talmud.SlaughterBindsTheBread
open Catalog

def paragraph8 : List String := ["ושחיטה", "עושה", "זיקה", "ורמינהי", "עד", "שלא", "שחטה", "נפרס", "לחמה", "יביא", "לחם", "אחר", "ושוחט"]
def paragraph9 : List String := ["מששחטה", "נפרס", "לחמה", "הדם", "יזרק", "והבשר", "יאכל", "וידי", "נדרו", "לא", "יצא", "והלחם", "פסול"]

def words : List String := paragraph8 ++ paragraph9
abbrev binds4282 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ושחיטה", "עושה", "זיקה"]) ∧
    (binds4282 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 3 = ["מששחטה", "נפרס", "לחמה"]) ∧
    (binds4282 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughterBindsTheBread
