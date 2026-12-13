import VerifiedTalmud.Catalog
/-! 87a:1. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.MourningPrepositions
open Catalog

def words : List String := ["והא", "גבי", "קרעים", "דכתיב", "על", "על", "דכתיב", "(שמואל", "ב", "א,", "יב)", "על", "שאול", "ועל", "יהונתן", "בנו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «king-saul» then atWords ["שאול"] else
  if p = «jonathan1» then atWords ["יהונתן"] else
  []

theorem repetition :
    witness «king-saul» = [12] ∧
    witness «jonathan1» = [14] ∧
    atWords ["על", "על"] = [4] ∧
    atWords ["על", "שאול"] = [11] ∧
    atWords ["ועל", "יהונתן"] = [13] := by decide

theorem relation :
    witness «king-saul» = [12] ∧
    witness «jonathan1» = [14] ∧
    atWords ["על", "שאול", "ועל", "יהונתן", "בנו"] = [11] := by decide

end Talmud.MourningPrepositions
