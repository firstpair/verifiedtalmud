import VerifiedTalmud.Catalog
/-! 119b:4–6. The first flag marks the side of the dilemma that requires each half to protect the other, the second that it does. On that side the halves do not combine, since neither protects the other. Rav Oshaya (רב אושעיא) is taken to be the catalog’s Rav Hoshaya (רב הושעיא), the same name in another spelling. The flags are as before. On the other side each half protects its own food, which suffices, so they combine; the Gemara leaves the dilemma for its proofs. -/
namespace Talmud.HalvesOfAFoodGuard
open Catalog

def paragraph4 : List String := ["רב", "אושעיא", "שומר", "אוכל", "שחלקו", "קמיבעיא", "ליה"]
def paragraph5 : List String := ["כיון", "דהאי", "לא", "מגין", "אהאי", "והאי", "לא", "מגין", "אהאי", "לא", "מצטרפת"]
def paragraph6 : List String := ["או", "דלמא", "כיון", "דהאי", "מגין", "אדידיה", "והאי", "מגין", "אדידיה", "מצטרפין"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev combines (requireMutual protectsOther : Bool) := !requireMutual || protectsOther

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 0).take 2 = ["רב", "אושעיא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 7).take 11 = ["כיון", "דהאי", "לא", "מגין", "אהאי", "והאי", "לא", "מגין", "אהאי", "לא", "מצטרפת"]) ∧
    (combines true false = false ∧ combines true true = true ∧ combines r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 20).take 8 = ["כיון", "דהאי", "מגין", "אדידיה", "והאי", "מגין", "אדידיה", "מצטרפין"]) ∧
    (combines false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HalvesOfAFoodGuard
