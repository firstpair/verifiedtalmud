import VerifiedTalmud.Catalog
/-! 37a:4–5. Fix Rabbi Akiva’s sale presumption and consider the surrounding land only. Compare trees with a pit or cistern which does not impair adjacent soil. Assume no express reservation of land. -/
namespace Talmud.LandAroundReservedTrees
open Catalog

def paragraph4 : List String := ["פשיטא", "מכר", "קרקע", "ושייר", "אילנות", "לפניו", "יש", "לו", "קרקע", "ואפילו", "לר'", "עקיבא", "דאמר", "מוכר", "בעין", "יפה", "מוכר", "ה\"מ", "גבי", "בור", "ודות"]
def paragraph5 : List String := ["דלא", "מכחשו", "בארעא", "אבל", "אילנות"]

def words : List String := paragraph4 ++ paragraph5
abbrev reserved (retained trees : Bool) := retained && trees

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 10).take 2 = ["לר'", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 8 = ["מכר", "קרקע", "ושייר", "אילנות", "לפניו", "יש", "לו", "קרקע"]) ∧
    (reserved true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 9 = ["דאמר", "מוכר", "בעין", "יפה", "מוכר", "ה\"מ", "גבי", "בור", "ודות"] ∧
     (words.drop 21).take 5 = ["דלא", "מכחשו", "בארעא", "אבל", "אילנות"]) ∧
    (reserved r true ≠ reserved r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LandAroundReservedTrees
