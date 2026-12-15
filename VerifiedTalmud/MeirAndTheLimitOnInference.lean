import VerifiedTalmud.Catalog
/-! 69b:5. Read the sentence as a challenge about Meir. Represent stringency on an ordered scale for the purpose of testing the inference. Use the distinction made in Zevachim 69b:7. The limit applies to an a fortiori derivation, so a separate scriptural argument escapes this particular objection. -/
namespace Talmud.MeirAndTheLimitOnInference
open Catalog

def words : List String := ["גמ׳", "ור\"מ", "לא", "דריש", "דיו", "והא", "דיו", "דאורייתא", "הוא"]

abbrev teacher := «rabbi-meir»
abbrev bounded (inferred : Bool) (source conclusion : Nat) := inferred → conclusion ≤ source

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 1 = ["ור\"מ"]) else
  false

theorem textualCase (s c : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 8 = ["ור\"מ", "לא", "דריש", "דיו", "והא", "דיו", "דאורייתא", "הוא"]) ∧
    (teacher = «rabbi-meir» ∧ (¬ bounded true s c ↔ s < c)) := by
  refine ⟨by decide, ?_⟩
  simp [teacher, bounded]

theorem consequence (s c : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 4 = ["והא", "דיו", "דאורייתא", "הוא"]) ∧
    (bounded false s c ∧ (bounded true s c ↔ c ≤ s)) := by
  refine ⟨by decide, ?_⟩
  simp [bounded]

end Talmud.MeirAndTheLimitOnInference
