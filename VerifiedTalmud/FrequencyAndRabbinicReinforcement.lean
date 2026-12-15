import VerifiedTalmud.Catalog
/-! 56b:1–3. Use the oral waiver context. In the first two examples reinforcement tracks prevalence. Include the donkey drivers as presented in the objection, without anticipating the response. -/
namespace Talmud.FrequencyAndRabbinicReinforcement
open Catalog

def paragraph1 : List String := ["וקיימא", "לן", "מאי", "כותב", "אומר"]
def paragraph2 : List String := ["אמר", "אביי", "לכל", "יש", "כתובה", "ולא", "לכל", "יש", "פירות", "מילתא", "דשכיחא", "עבדו", "בה", "רבנן", "חיזוק", "מילתא", "דלא", "שכיחא", "לא", "עבדו", "בה", "רבנן", "חיזוק"]
def paragraph3 : List String := ["הרי", "חמרים", "דשכיחי", "ולא", "עבדו", "לה", "רבנן", "חיזוק"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
inductive CaseKind where | contract | produce | drivers deriving DecidableEq
open CaseKind
abbrev frequent (c : CaseKind) := c != produce
abbrev strengthened (c : CaseKind) := c == contract

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 3 = ["מאי", "כותב", "אומר"] ∧
     (words.drop 5).take 9 = ["אמר", "אביי", "לכל", "יש", "כתובה", "ולא", "לכל", "יש", "פירות"] ∧
     (words.drop 14).take 6 = ["מילתא", "דשכיחא", "עבדו", "בה", "רבנן", "חיזוק"]) ∧
    (frequent contract = strengthened contract ∧ frequent produce = strengthened produce ∧ strengthened contract ≠ strengthened produce) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 28).take 8 = ["הרי", "חמרים", "דשכיחי", "ולא", "עבדו", "לה", "רבנן", "חיזוק"]) ∧
    (¬ (∀ c : CaseKind, frequent c = true → strengthened c = true)) := by
  refine ⟨by decide, ?_⟩
  intro h; have bad := h drivers rfl; contradiction

end Talmud.FrequencyAndRabbinicReinforcement
