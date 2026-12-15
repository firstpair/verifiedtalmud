import VerifiedTalmud.Catalog
/-! 61b:10. Use normal storage to distinguish the building example from atypical storage in a stack. Assume all other grounds of liability. Treat the two valuations as disjoint parts of the whole loss. All contents in this example qualify. -/
namespace Talmud.OrdinaryStorageInsideTheHouse
open Catalog

def words : List String := ["ומודים", "חכמים", "לר\"י", "במדליק", "את", "הבירה", "שהוא", "משלם", "כל", "מה", "שבתוכה", "שכן", "דרך", "בני", "אדם", "להניח", "בבתים:"]

abbrev pays (yehuda usual : Bool) := yehuda || usual

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 1 = ["לר\"י"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["ומודים", "חכמים", "לר\"י", "במדליק", "את", "הבירה"] ∧
     (words.drop 11).take 6 = ["שכן", "דרך", "בני", "אדם", "להניח", "בבתים:"]) ∧
    (pays true u = pays false u ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (v h : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 5 = ["שהוא", "משלם", "כל", "מה", "שבתוכה"]) ∧
    ((if pays false true then v+h else v) - v = h) := by
  refine ⟨by decide, ?_⟩
  simp [pays]

end Talmud.OrdinaryStorageInsideTheHouse
