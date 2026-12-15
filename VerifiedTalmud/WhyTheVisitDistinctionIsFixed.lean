import VerifiedTalmud.Catalog
/-! 39a:6. For Shmuel, as the preceding paragraph sets out, the mishna deals with a visitor whose property is forbidden to the sick man and the baraita with the reverse. The flags mark the mishna’s case and that the vow forbids the visitor’s property. The Gemara asks why the split is stated without qualification. The flag marks that the bracketed word אמר is kept, so that Rava reports in Shmuel’s name; with it deleted, as the English reads, Rava answers about Shmuel’s view. Both readings name Rava and Shmuel. -/
namespace Talmud.WhyTheVisitDistinctionIsFixed
open Catalog

def words : List String := ["מאי", "פסקא", "אמר", "רבא", "(אמר)", "שמואל"]

abbrev forbiddenSide (mishnaCase visitorsProperty : Bool) : Bool := mishnaCase == visitorsProperty
abbrev namedSpeakers (rava viaShmuel : Bool) : Nat := (if rava then 1 else 0) + (if viaShmuel then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["רבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 2 = ["מאי", "פסקא"]) ∧
    (forbiddenSide true v = v ∧ forbiddenSide false v = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 4 = ["אמר", "רבא", "(אמר)", "שמואל"]) ∧
    (namedSpeakers true v = 2 ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.WhyTheVisitDistinctionIsFixed
