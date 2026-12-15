import VerifiedTalmud.Catalog
/-! 1:1:7. Read the appeal to knowing as a necessary capacity for this obligation. Other requirements remain independent. Allow other independent grounds of exemption. -/
namespace Talmud.KnowledgeAndThePilgrimageExemption
open Catalog

def words : List String := ["שׁוֹטֶה.", "אָמַר", "רִבִּי", "לָעְזָר.", "אַתָּה", "הָרְאֵתָ", "לָדַעַת."]

abbrev passes (capable other : Bool) := capable && other

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 2 = ["רִבִּי", "לָעְזָר."]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 7 = ["שׁוֹטֶה.", "אָמַר", "רִבִּי", "לָעְזָר.", "אַתָּה", "הָרְאֵתָ", "לָדַעַת."]) ∧
    (passes false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 4).take 3 = ["אַתָּה", "הָרְאֵתָ", "לָדַעַת."]) ∧
    (passes true o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.KnowledgeAndThePilgrimageExemption
