import VerifiedTalmud.Catalog
/-! 108a:9–10. The flags mark a horn for bird pairs taught in the first clause and a separate horn for the surplus of bird pairs. The horn for bird pairs is already taught in the first clause, so it is counted whatever is said about the surplus. Rabbi Oshaya’s version has one horn for bird pairs and another for their surplus, two in all; a surplus horn adds one to whatever the first clause gives. -/
namespace Talmud.HornsForBirdOfferings
open Catalog

def paragraph9 : List String := ["ושמואל", "מאי", "טעמא", "לא", "אמר", "כרבי", "אושעיא", "קינין", "תנא", "ליה", "רישא"]
def paragraph10 : List String := ["ור'", "אושעיא", "תני", "ולא", "תני", "קינין", "והתני", "רבי", "אושעיא", "ותני", "קינין", "חד", "לקינין", "וחד", "למותר", "קינין"]

def words : List String := paragraph9 ++ paragraph10
abbrev birdHorns (taughtInHead surplusApart : Bool) : Nat := (if taughtInHead then 1 else 0) + (if surplusApart then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 6).take 1 = ["אושעיא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 7).take 4 = ["קינין", "תנא", "ליה", "רישא"]) ∧
    (1 ≤ birdHorns true s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 22).take 5 = ["חד", "לקינין", "וחד", "למותר", "קינין"]) ∧
    (birdHorns true true = 2 ∧ birdHorns h true = birdHorns h false + 1) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HornsForBirdOfferings
