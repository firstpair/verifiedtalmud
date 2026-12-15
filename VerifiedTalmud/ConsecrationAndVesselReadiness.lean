import VerifiedTalmud.Catalog
/-! 10a:6–7. For these items record misuse, susceptibility to the specified defects, and piggul in order. Treat placement as a subsequent stage. The final coordinate isolates piggul from the other consequences of vessel consecration. -/
namespace Talmud.ConsecrationAndVesselReadiness
open Catalog

def paragraph6 : List String := ["מתני׳", "הקומץ", "והלבונה", "והקטורת", "ומנחת", "כהנים", "ומנחת", "כהן", "משיח", "ומנחת", "נסכים", "מועלין", "בהם", "משהוקדשו"]
def paragraph7 : List String := ["קדשן", "בכלי", "הוכשר", "ליפסל", "בטבול", "יום", "ובמחוסר", "כפורים", "ובלינה", "וחייבין", "עליו", "משום", "נותר", "ומשום", "טמא", "ופיגול", "אין", "בה"]

def words : List String := paragraph6 ++ paragraph7
abbrev exposure (dedicated vessel : Bool) := (dedicated,dedicated && vessel,false)

theorem textualCase (d v : Bool) :
    ((words.drop 1).take 3 = ["הקומץ", "והלבונה", "והקטורת"] ∧
     (words.drop 11).take 3 = ["מועלין", "בהם", "משהוקדשו"] ∧
     (words.drop 14).take 9 = ["קדשן", "בכלי", "הוכשר", "ליפסל", "בטבול", "יום", "ובמחוסר", "כפורים", "ובלינה"]) ∧
    (exposure d v = (true,false,false) ↔ d = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases v <;> decide

theorem consequence  :
    ((words.drop 14).take 2 = ["קדשן", "בכלי"] ∧
     (words.drop 23).take 9 = ["וחייבין", "עליו", "משום", "נותר", "ומשום", "טמא", "ופיגול", "אין", "בה"]) ∧
    (exposure true true = (true,true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsecrationAndVesselReadiness
