import VerifiedTalmud.Catalog
/-! 24b:22. For the three materials listed in support of Rav Huna, replacing cloth with leather and leather with sackcloth preserves the ruling when worn in the same way. Given at least one listed material, the applicability of this particular permission reduces to wearing it around the waist. -/
namespace Talmud.HunaAndTheThreeCoverings
open Catalog

def words : List String := ["אמר", "רב", "הונא", "היתה", "טליתו", "חגורה", "לו", "על", "מתניו", "מותר", "לקרות", "ק\"ש", "תניא", "נמי", "הכי", "היתה", "טליתו", "של", "בגד", "ושל", "עור", "ושל", "שק", "חגורה", "על", "מתניו", "מותר", "לקרות", "ק\"ש"]

def support (girded cloth leather sack : Bool) := girded && (cloth || leather || sack)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 17).take 6 = ["של", "בגד", "ושל", "עור", "ושל", "שק"] ∧
     (words.drop 23).take 6 = ["חגורה", "על", "מתניו", "מותר", "לקרות", "ק\"ש"]) ∧
    (support g true false false = support g false true false ∧ support g false true false = support g false false true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g c l s : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 3).take 9 = ["היתה", "טליתו", "חגורה", "לו", "על", "מתניו", "מותר", "לקרות", "ק\"ש"]) ∧
    ((c || l || s) = true → support g c l s = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> cases l <;> cases s <;> decide

end Talmud.HunaAndTheThreeCoverings
