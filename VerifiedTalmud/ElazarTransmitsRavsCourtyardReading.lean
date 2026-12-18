import VerifiedTalmud.Catalog
import VerifiedTalmud.CourtyardUseSeparation
/-! 15b:28. The attribution runs from Rav to Rabbi Elazar. The application on Bava Kamma 16a treats the courtyard as exclusive for produce and shared for oxen. Apply the compiled Tarfon model on 16a to the view transmitted here. The two variables denote the other party’s rights for produce and for oxen. Tarfon occurs in the continuation. -/
namespace Talmud.ElazarTransmitsRavsCourtyardReading
open Catalog

def words : List String := ["רבי", "אלעזר", "משמיה", "דרב", "אמר"]

abbrev chain1253 := («rav»,«rabbi-elazar-b-pedat»)
abbrev classification1253 := Talmud.CourtyardUseSeparation.test «rabbi-tarfon»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["רבי", "אלעזר"]) else
  if p = «rav» then decide ((words.drop 3).take 1 = ["דרב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["רבי", "אלעזר", "משמיה", "דרב", "אמר"]) ∧
    (chain1253.1 = «rav» ∧ chain1253.2 = «rabbi-elazar-b-pedat» ∧ classification1253 True False True) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl,rfl,Or.inl ⟨True.intro, id⟩⟩

theorem consequence (t o : Prop) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["רבי", "אלעזר", "משמיה", "דרב", "אמר"]) ∧
    ((classification1253 True t o ∧ ¬ classification1253 False t o) ↔ ¬ t ∧ o) := by
  refine ⟨by decide, ?_⟩
  exact Talmud.CourtyardUseSeparation.criterion t o

end Talmud.ElazarTransmitsRavsCourtyardReading
