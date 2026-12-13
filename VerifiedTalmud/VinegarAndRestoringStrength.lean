import VerifiedTalmud.Catalog
/-! 81b:10. Among the three liquids under discussion, vinegar alone is assigned liability by the inference associated with Rabbi. Any two liable drinks drawn from this list must coincide. The argument cannot establish the same result for a fourth, unlisted liquid. -/
namespace Talmud.VinegarAndRestoringStrength
open Catalog

def words : List String := ["שתה", "ציר", "או", "מורייס", "פטור", "הא", "חומץ", "חייב", "מתני'", "מני", "רבי", "היא", "דתניא", "ר'", "אומר", "חומץ", "משיב", "את", "הנפש"]

inductive Drink where | brine | fishSauce | vinegar deriving DecidableEq
def liable : Drink → Bool
  | .vinegar => true
  | _ => false

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 10).take 1 = ["רבי"]) else
  false

theorem textualCase (d : Drink) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 8 = ["שתה", "ציר", "או", "מורייס", "פטור", "הא", "חומץ", "חייב"] ∧
     (words.drop 15).take 4 = ["חומץ", "משיב", "את", "הנפש"]) ∧
    (liable d = true ↔ d ≠ .brine ∧ d ≠ .fishSauce) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Drink) :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 4 = ["מתני'", "מני", "רבי", "היא"] ∧
     (words.drop 15).take 4 = ["חומץ", "משיב", "את", "הנפש"]) ∧
    (liable a = true → liable b = true → a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.VinegarAndRestoringStrength
