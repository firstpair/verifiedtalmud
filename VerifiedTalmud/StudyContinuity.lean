import VerifiedTalmud.Catalog
import VerifiedTalmud.StudySubstitution
/-! SOURCE Jerusalem Pesachim 3:7:5–6 and Jerusalem Chagigah 1:7:6. MODELING Apply the Caesarean proviso after each withdrawal. A person may withdraw only while another performer remains. This differs from simultaneous decisions based on one earlier snapshot. -/
namespace Talmud.StudyContinuity
open Catalog

def pesachWords : List String := ["בְּשֶׁיֶּשׁ", "שָׁם", "מִי", "שֶׁיַּעֲשֶׂה.", "אֲבָל", "אִם", "אֵין", "שָׁם", "מִי", "שֶׁיַּעֲשֶׂה", "הַמַּעֲשֶׂה", "קוֹדֵם."]
def festivalWords : List String := ["בְּשֶׁיֵּשׁ", "שָׁם", "מִי", "שֶׁיַּעֲשֶׂה.", "אֲבָל", "אִם", "אֵין", "שָׁם", "מִי", "שֶׁיַּעֲשֶׂה", "הַמַּעֲשֶׂה", "קוֹדֵם", "לַתַּלְמוּד."]

open StudySubstitution
def remaining (a : Person → Prop) (skip : List Person) (p : Person) := a p ∧ p ∉ skip
inductive Safe (a : Person → Prop) : List Person → Prop where
  | start : Safe a []
  | withdraw {s : List Person} {p : Person} :
      Safe a s → defer p (remaining a s) → Safe a (p :: s)
theorem preserve (a : Person → Prop) (s : List Person) (safe : Safe a s)
    (initial : a «rebbi-hananiah-b-rebbi-abbahu») : ∃ p, remaining a s p := by
  cases safe with
  | start => exact ⟨«rebbi-hananiah-b-rebbi-abbahu»,initial,by simp⟩
  | withdraw _ h =>
    rename_i s p
    obtain ⟨q,⟨hq,hqs⟩,hne⟩ := h
    exact ⟨q,hq,by simp [hne,hqs]⟩
theorem sole (a : Person → Prop) (s : List Person) (h : Safe a s)
    (initial : a «rebbi-hananiah-b-rebbi-abbahu») (none : ¬defer «rebbi-hananiah-b-rebbi-abbahu» (remaining a s)) :
    ∀ p, remaining a s p ↔ p = «rebbi-hananiah-b-rebbi-abbahu» := by
  obtain ⟨q,hq⟩ := preserve a s h initial
  have e : q = «rebbi-hananiah-b-rebbi-abbahu» := Classical.byContradiction fun n => none ⟨q,hq,n⟩
  subst q
  exact necessary _ _ (show sent «rabbi-abahu» «rebbi-hananiah-b-rebbi-abbahu» from ⟨rfl,rfl⟩) hq |>.mp none
theorem impossible (a : Person → Prop) (s : List Person) (initial : a «rebbi-hananiah-b-rebbi-abbahu»)
    (all : ∀ p, a p → p ∈ s) : ¬Safe a s := by
  intro h
  obtain ⟨p,hp,n⟩ := preserve a s h initial
  exact n (all p hp)
theorem endings : pesachWords.length + 1 = festivalWords.length ∧ pesachWords.length = 12 := by decide

end Talmud.StudyContinuity
