import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TempleDonations
open Catalog

/- SOURCE: Arakhin 6a:2–3.
MODELING: Compare Yohanan’s two stages for the gifts in these baraitot. Assume an item is judged at a single offer tick and building completion at that tick counts as the later stage. No policy for other donations is inferred. -/

def accepts (p : Person) (done time : Nat) (defined : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ done ≤ time ∧ ¬defined

def attribution2 : List String := ["א\"ר", "אילא", "א\"ר", "יוחנן", "לא", "קשיא", "הא", "בתחילה", "הא", "בסוף"]
def attribution3 : List String := ["דאמר", "ר'", "אסי", "אמר", "רבי", "יוחנן", "בתחילה", "אפילו", "מים", "ומלח", "אין", "מקבלין", "מהם", "בסוף", "דבר", "המסויים", "אין", "מקבלין", "דבר", "שאינו", "מסויים", "מקבלין", "היכי", "דמי", "דבר", "המסויים", "אמר", "רב", "יוסף", "כגון", "אמה", "כליא", "עורב"]

def participant (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((attribution2.drop 0).take 2 = ["א\"ר", "אילא"]) else
  if p = «rabbi-assi» then decide ((attribution3.drop 1).take 2 = ["ר'", "אסי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((attribution3.drop 27).take 2 = ["רב", "יוסף"]) else
  false

theorem crossing (d a b : Nat) (x : Prop) :
    (participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rav-yosef-b-chiyya» = true) ∧
    ((¬accepts «rabbi-yochanan-b-napacha» d a x ∧ accepts «rabbi-yochanan-b-napacha» d b x)
    ↔ a < d ∧ d ≤ b ∧ ¬x) := by
  refine ⟨by decide, ?_⟩
  unfold accepts
  grind

theorem eventual (d : Nat) (x : Prop) :
    (participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rav-yosef-b-chiyya» = true) ∧
    ((∀ a, ∃ b ≥ a, accepts «rabbi-yochanan-b-napacha» d b x) ↔ ¬x) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro k
    obtain ⟨_,_,h⟩ := k d
    exact h.2.2
  · exact fun h a => ⟨max a d,by omega,rfl,by omega,h⟩

theorem detect (d e : Nat) :
    (participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rav-yosef-b-chiyya» = true) ∧
    ((∀ t, accepts «rabbi-yochanan-b-napacha» d t False ↔
      accepts «rabbi-yochanan-b-napacha» e t False) ↔ d = e) := by
  refine ⟨by decide, ?_⟩
  simp [accepts]
  constructor
  · intro h
    have := h d
    have := h e
    omega
  · grind

end Talmud.TempleDonations
