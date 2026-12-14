import VerifiedTalmud.Catalog
/-! 45b:17–18. The flags record whether the ruling follows Ben Nanas and whether the missing item is the sheep (otherwise the loaves). Ben Nanas derives “they shall be” from “they shall be” and lets the missing sheep hold back the loaves; Rabbi Akiva lets the missing loaves hold back the sheep. The flags record whether the analogy uses identical words and whether identical words are available. Where an identical word exists, a merely similar one is not used. -/
namespace Talmud.SheepAndLoavesAnalogy
open Catalog

def paragraph17 : List String := ["ובן", "ננס", "גמר", "יהיו", "[יהיו]", "מה", "להלן", "כבשים", "אף", "כאן", "כבשים"]
def paragraph18 : List String := ["ובן", "ננס", "נמי", "נילף", "מתהיינה", "מה", "להלן", "לחם", "אף", "כאן", "לחם", "דנין", "יהיו", "מיהיו", "ואין", "דנין", "יהיו", "מתהיינה"]

def words : List String := paragraph17 ++ paragraph18
abbrev holdsBack (benNanasView sheepMissing : Bool) := benNanasView == sheepMissing
abbrev analogyPreferred (identicalTerms identicalAvailable : Bool) := identicalTerms || !identicalAvailable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-nannas» then decide ((words.drop 0).take 2 = ["ובן", "ננס"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 0).take 11 = ["ובן", "ננס", "גמר", "יהיו", "[יהיו]", "מה", "להלן", "כבשים", "אף", "כאן", "כבשים"]) ∧
    (holdsBack true s = s ∧ holdsBack false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 22).take 7 = ["דנין", "יהיו", "מיהיו", "ואין", "דנין", "יהיו", "מתהיינה"]) ∧
    (analogyPreferred false true = false ∧ analogyPreferred true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SheepAndLoavesAnalogy
