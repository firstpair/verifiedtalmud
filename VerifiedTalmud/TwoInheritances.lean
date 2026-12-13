import VerifiedTalmud.Catalog
/-! Bava Batra 111b:14–15, 112a:1–5. Test the alternative suggested for Phinehas against the additional example of Segub’s son. These are candidate explanations in a dialectic. -/
namespace Talmud.TwoInheritances
open Catalog

def report : List String := ["ושגוב", "הוליד", "את", "יאיר", "ויהי", "לו", "עשרים", "ושלש", "ערים", "בארץ", "הגלעד"]

inductive Route where | wife | mother
open Route
def explains (p : Person) (r : Route) :=
  (p = «pinchas» ∧ (r = wife ∨ r = mother)) ∨ (p = «seguv» ∧ r = wife)
theorem ambiguity : explains «pinchas» wife ∧ explains «pinchas» mother := by simp [explains]
theorem joint (r : Route) : explains «pinchas» r ∧ explains «seguv» r ↔ r = wife := by
  have : «seguv» ≠ «pinchas» := by decide
  simp [explains,this]
  grind
theorem cities : report.drop 6 = ["עשרים","ושלש","ערים","בארץ","הגלעד"] ∧
    report.take 4 = ["ושגוב","הוליד","את","יאיר"] := by decide

end Talmud.TwoInheritances
