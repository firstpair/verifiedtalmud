import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 32a:3. The opinion transmitted by Rav Hananel is read as governing blank margins. One version attributes the scribe's clip measure to Samuel bar Jacob, another to Menashya bar Jacob.
MODEL: One full clip above and below is a minimum. Assume linear dimensions in a common unit, with the text height fixed.
-/
namespace Talmud.ScribeMargins
open Catalog

def fits (report : Person) (clip top bottom : Nat) :=
  report = «rebbi-samuel-b-jacob» ∧ clip ≤ top ∧ clip ≤ bottom

theorem feasibility (sheet body clip : Nat) :
    (∃ a b, a+body+b = sheet ∧ fits «rebbi-samuel-b-jacob» clip a b) ↔
    body + 2*clip ≤ sheet := by
  simp only [fits,eq_self,true_and]
  constructor
  · rintro ⟨a,b,h⟩
    omega
  · exact fun h => ⟨clip,sheet-body-clip,by omega⟩

theorem tight (a b text clip : Nat) (h : fits «rebbi-samuel-b-jacob» clip a b)
    (k : a+text+b = text+2*clip) : a=clip ∧ b=clip := by
  unfold fits at h
  omega

theorem asymmetric (clip : Nat) (h : clip > 0) :
    ¬ fits «rebbi-samuel-b-jacob» clip (clip-1) (clip+1) := by
  simp [fits]
  omega

end Talmud.ScribeMargins
