import VerifiedTalmud.Catalog
/-! 44b:2–4. Count three stringencies: a permanent prohibition, a prohibition of benefit, and no release. The nazirite has none and diverse kinds have all three. Orla shares two of the three stringencies. -/
namespace Talmud.TasteLikeSubstanceByInference
open Catalog

def paragraph2 : List String := ["מכאן", "אתה", "דן", "לכל", "התורה", "כולה", "ומה", "נזיר", "שאין", "איסורו", "איסור", "עולם", "ואין", "איסורו", "איסור", "הנאה", "ויש", "היתר", "לאיסורו", "עשה", "בו", "טעם", "כעיקר", "כלאים", "שאיסורו", "איסור", "עולם", "ואיסורו", "איסור", "הנאה", "ואין", "היתר", "לאיסורו", "אינו", "דין", "שיעשה", "טעם", "כעיקר"]
def paragraph3 : List String := ["והוא", "הדין", "לערלה", "בשתים"]
def paragraph4 : List String := ["הא", "מני", "רבנן", "היא", "ורבי", "יוחנן", "דאמר", "כרבי", "עקיבא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 46).take 3 = ["ורבי", "יוחנן", "דאמר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 49).take 2 = ["כרבי", "עקיבא"]) else
  false

theorem textualCase (nazir kilayim : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 33).take 5 = ["אינו", "דין", "שיעשה", "טעם", "כעיקר"]) ∧
    (nazir = 0 → kilayim = 3 → nazir < kilayim) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (nazir orla : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 38).take 4 = ["והוא", "הדין", "לערלה", "בשתים"]) ∧
    (nazir = 0 → orla = 2 → nazir < orla) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TasteLikeSubstanceByInference
