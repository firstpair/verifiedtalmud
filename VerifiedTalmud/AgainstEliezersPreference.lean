import VerifiedTalmud.Catalog
/-! 130b:1. The aligned reading resolves the abbreviation as Eliezer. The negative particle immediately precedes the word for approval. Interpret the initial negation as denying approval. This makes no inference about the ruling of the other Sages. -/
namespace Talmud.AgainstEliezersPreference
open Catalog

def words : List String := ["שלא", "ברצון", "ר\"א"]

abbrev assent (negative : Bool) := !negative

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 3 = ["שלא", "ברצון", "ר\"א"]) ∧
    (words.take 2 = ["שלא","ברצון"] ∧ words.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 2 = ["שלא", "ברצון"]) ∧
    (assent (words.head? == some "שלא") = false ∧ assent false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgainstEliezersPreference
