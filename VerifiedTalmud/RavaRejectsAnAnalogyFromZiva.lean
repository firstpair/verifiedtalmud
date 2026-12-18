import VerifiedTalmud.Catalog
/-! 56a:6. Model whether this analogy remains available. The source case has a further causal role in impurity. No final purity classification is inferred. Hold the shared feature fixed and vary just the objection identified in the reply. -/
namespace Talmud.RavaRejectsAnAnalogyFromZiva
open Catalog

def words : List String := ["ונילף", "מזובו", "מה", "זובו", "שאין", "מתעגל", "ויוצא", "מטמא", "אף", "כל", "אמר", "רבא", "מזובו", "ליכא", "למילף", "שכן", "גורם", "טומאה", "לאחרים"]

abbrev argument1271 (sameFlow specialCause : Bool) := sameFlow && !specialCause

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 1 = ["רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["ונילף", "מזובו", "מה", "זובו", "שאין", "מתעגל", "ויוצא", "מטמא"] ∧
     (words.drop 10).take 9 = ["אמר", "רבא", "מזובו", "ליכא", "למילף", "שכן", "גורם", "טומאה", "לאחרים"]) ∧
    (argument1271 f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 7 = ["מזובו", "ליכא", "למילף", "שכן", "גורם", "טומאה", "לאחרים"]) ∧
    (argument1271 f false ≠ argument1271 f true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RavaRejectsAnAnalogyFromZiva
