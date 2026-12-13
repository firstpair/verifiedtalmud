import VerifiedTalmud.Catalog
/-! 97a:4–5. Use the final prohibited batch as the limit, respectively two, one and three. Restrict to the batches actually compared, through the next one. Each baseline has a distinct last prohibited batch. If the added condition matters twice for one batch, the two baselines must coincide. -/
namespace Talmud.MeirSuccessiveWashings
open Catalog

def paragraph4 : List String := ["ת\"ר", "שמרים", "של", "תרומה", "ראשון", "ושני", "אסור", "ושלישי", "מותר", "רבי", "מאיר", "אומר", "אף", "שלישי", "בנותן", "טעם"]
def paragraph5 : List String := ["ושל", "מעשר", "ראשון", "אסור", "שני", "מותר", "רבי", "מאיר", "אומר", "אף", "שני", "בנותן", "טעם", "ושל", "הקדש", "שלישי", "אסור", "ורביעי", "מותר", "ר\"מ", "אומר", "אף", "רביעי", "בנותן", "טעם"]

def words : List String := paragraph4 ++ paragraph5
abbrev special (limit batch : Nat) (taste : Bool) := batch ≤ limit ∨ (batch = limit+1 ∧ taste = true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 1 = ["מאיר"]) else
  false

theorem textualCase (n b : Nat) (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 9 = ["ושלישי", "מותר", "רבי", "מאיר", "אומר", "אף", "שלישי", "בנותן", "טעם"] ∧
     (words.drop 25).take 4 = ["אף", "שני", "בנותן", "טעם"] ∧
     (words.drop 37).take 4 = ["אף", "רביעי", "בנותן", "טעם"]) ∧
    ((special n b t ∧ ¬ b ≤ n) ↔ b = n+1 ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> simp [special] <;> omega

theorem consequence (n m b : Nat) (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 5 = ["של", "תרומה", "ראשון", "ושני", "אסור"] ∧
     (words.drop 16).take 4 = ["ושל", "מעשר", "ראשון", "אסור"] ∧
     (words.drop 29).take 4 = ["ושל", "הקדש", "שלישי", "אסור"]) ∧
    (special n b t → b > n → special m b t → b > m → n = m) := by
  refine ⟨by decide, ?_⟩
  unfold special
  rintro (h | ⟨h,_⟩) hn (g | ⟨g,_⟩) hm <;> omega

end Talmud.MeirSuccessiveWashings
