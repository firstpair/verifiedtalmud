import VerifiedTalmud.Catalog
/-! 30b:8. Represent access by the poor and the rich independently in the quoted comparison with the sabbatical year. Compare the two tests on all combinations of access. -/
namespace Talmud.OwnerlessnessAndTheTwoClasses
open Catalog

def words : List String := ["ומי", "הוי", "הפקר", "כי", "האי", "גוונא", "והתנן", "בש\"א", "הפקר", "לעניים", "הפקר", "וב\"ה", "אומרים", "אינו", "הפקר", "עד", "שיהא", "הפקר", "לעניים", "ולעשירים", "כשמיטה"]

abbrev shammaiHouse (poor _rich : Bool) := poor
abbrev hillelHouse (poor rich : Bool) := poor && rich

theorem textualCase (p r : Bool) :
    ((words.drop 7).take 4 = ["בש\"א", "הפקר", "לעניים", "הפקר"] ∧
     (words.drop 11).take 10 = ["וב\"ה", "אומרים", "אינו", "הפקר", "עד", "שיהא", "הפקר", "לעניים", "ולעשירים", "כשמיטה"]) ∧
    (shammaiHouse p r ≠ hillelHouse p r ↔ p = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

theorem consequence (p r : Bool) :
    ((words.drop 13).take 8 = ["אינו", "הפקר", "עד", "שיהא", "הפקר", "לעניים", "ולעשירים", "כשמיטה"]) ∧
    (hillelHouse p r = true → shammaiHouse p r = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.OwnerlessnessAndTheTwoClasses
