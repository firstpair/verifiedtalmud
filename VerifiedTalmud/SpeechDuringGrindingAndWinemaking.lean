import VerifiedTalmud.Catalog
/-! 6b:6. Represent the four spoken words in their reported order and compare the two halves. Represent the stated directions by signs relative to silence. No numerical magnitude or empirical claim is intended. -/
namespace Talmud.SpeechDuringGrindingAndWinemaking
open Catalog

def words : List String := ["אמר", "מר", "כשהוא", "שוחק", "אומר", "היטב", "הדק", "הדק", "היטב", "מסייע", "ליה", "לר'", "יוחנן", "דאמר", "ר\"י", "כשם", "שהדיבור", "רע", "ליין", "כן", "הדיבור", "יפה", "לבשמים"]

abbrev chant := ["היטב", "הדק", "הדק", "היטב"]
abbrev speechEffect (spices speaking : Bool) : Int := if speaking then (if spices then 1 else -1) else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["לר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 7 = ["כשהוא", "שוחק", "אומר", "היטב", "הדק", "הדק", "היטב"]) ∧
    (chant.drop 2 = (chant.take 2).reverse ∧ chant.take 2 ≠ chant.drop 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 8 = ["כשם", "שהדיבור", "רע", "ליין", "כן", "הדיבור", "יפה", "לבשמים"]) ∧
    (speechEffect false true < speechEffect false false ∧ speechEffect true false < speechEffect true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpeechDuringGrindingAndWinemaking
