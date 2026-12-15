import VerifiedTalmud.Catalog
/-! 90a:1–2. The first tanna says there is no liability for piggul, notar or impurity; Rabbi Akiva says there is misuse and liability. The flag selects Rabbi Akiva’s view. Rabbi Akiva; anyone the model marks as so ruling is he. The Gemara says they disagree whether leaving disqualifies the portions. -/
namespace Talmud.AkivaOnPortionsTakenOut
open Catalog

def paragraph1 : List String := ["ואין", "חייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא", "ר\"ע", "אומר", "מועלין", "בהן", "וחייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא"]
def paragraph2 : List String := ["מאי", "לאו", "בדהדר", "עיילינהו", "פליגי", "ובהא", "פליגי", "דמר", "סבר", "מיפסלי", "ביוצא", "ומר", "סבר", "לא", "מיפסלי", "ביוצא"]

def words : List String := paragraph1 ++ paragraph2
abbrev liable (akivaView : Bool) : Bool := akivaView
abbrev rules (p : Person) : Bool := decide (p = «rabbi-akiva»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 7).take 2 = ["ר\"ע", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 4 = ["מועלין", "בהן", "וחייבין", "עליהן"]) ∧
    (liable true = true ∧ liable false = false ∧ liable a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 4 = ["ר\"ע", "אומר", "מועלין", "בהן"]) ∧
    (∀ p : Person, rules p = true → p = «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.AkivaOnPortionsTakenOut
