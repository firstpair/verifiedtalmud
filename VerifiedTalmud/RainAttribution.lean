import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RainAttribution
open Catalog

/- SOURCE: Taanit 4a:14–15.
MODELING: Use arbitrary ordered ticks and treat the assumed identification of requesting and mentioning as equality of first times. Distinguishing them allows equality but does not require it. First version only. -/

def compatible (p : Person) (mention request : Nat) :=
  (p = rava ∧ mention = request) ∨ (p = abaye ∧ mention ≤ request)

def attribution14 : List String := ["אין", "שואלין", "את", "הגשמים", "כו':", "סברוה", "שאלה", "והזכרה", "חדא", "מילתא", "היא", "מאן", "תנא", "אמר", "רבא", "ר'", "יהושע", "היא", "דאמר", "משעת", "הנחתו"]
def attribution15 : List String := ["א\"ל", "אביי", "אפילו", "תימא", "רבי", "אליעזר", "שאלה", "לחוד", "והזכרה", "לחוד"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution14.drop 16).take 1 = ["יהושע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution15.drop 5).take 1 = ["אליעזר"]) else
  false

theorem exclusive (m r : Nat) :
    (participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((compatible abaye m r ∧ ¬ compatible rava m r) ↔ m < r) := by
  refine ⟨by decide, ?_⟩
  have ne : rava ≠ abaye := by decide
  simp [compatible,ne,Ne.symm ne]
  <;> omega

theorem timing (first last : Nat) (h : first < last) :
    (participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (compatible rava last last ∧ compatible abaye last last ∧
    compatible abaye first last ∧ ¬ compatible rava first last) := by
  refine ⟨by decide, ?_⟩
  exact ⟨Or.inl ⟨rfl,rfl⟩, Or.inr ⟨rfl,Nat.le_refl _⟩,(exclusive first last).2.mpr h⟩

end Talmud.RainAttribution
