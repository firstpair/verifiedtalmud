import VerifiedTalmud.Catalog
/-! 17a:1–3. The first flag says the court said “go give him”, the second that the ruling follows Rav Zevid. After “go give him” he is believed. Only after “you are liable” under the first view; Rav Zevid, in Rav Naḥman’s name, believes him in both cases. -/
namespace Talmud.GoGiveHimOrYouAreLiable
open Catalog

def paragraph1 : List String := ["ואמר", "פרעתי", "נאמן", "בא", "מלוה", "לכתוב", "אין", "כותבין", "ונותנין", "לו"]
def paragraph2 : List String := ["חייב", "אתה", "ליתן", "לו", "ואמר", "פרעתי", "אינו", "נאמן", "בא", "מלוה", "לכתוב", "כותבין", "ונותנין", "לו"]
def paragraph3 : List String := ["רב", "זביד", "משמיה", "דר\"נ", "אמר", "בין", "צא", "תן", "לו", "בין", "חייב", "אתה", "ליתן", "לו", "ואמר", "פרעתי", "נאמן", "בא", "מלוה", "לכתוב", "אין", "כותבין", "ונותנין", "לו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev believedPaid (toldGoGive zevidView : Bool) : Bool := toldGoGive || zevidView

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 25).take 1 = ["זביד"]) else
  false

theorem textualCase  :
    (inPassage «rav-zevid» = true ∧
     (words.drop 0).take 10 = ["ואמר", "פרעתי", "נאמן", "בא", "מלוה", "לכתוב", "אין", "כותבין", "ונותנין", "לו"]) ∧
    (believedPaid true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 10).take 8 = ["חייב", "אתה", "ליתן", "לו", "ואמר", "פרעתי", "אינו", "נאמן"]) ∧
    (believedPaid a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GoGiveHimOrYouAreLiable
