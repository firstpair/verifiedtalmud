import VerifiedTalmud.Catalog
/-! 65a:1–4. Check the presence condition for release in the reported dispute. The place Midian is not a participant. A hearing may have several people in attendance. This model tests compliance with the stated procedure, not the validity of the result. -/
namespace Talmud.OathHearing
open Catalog

def heard (vower affected : Person) (present : List Person) :=
  vower ∈ present ∧ affected ∈ present
theorem absent (l : List Person) (h : «zedekiah» ∈ l) :
    ¬heard «zedekiah» «nebuchadnezzar» l ↔ «nebuchadnezzar» ∉ l := by simp [heard,h]
theorem supplement (l : List Person) (h : «zedekiah» ∈ l) (a : «nebuchadnezzar» ∉ l) (p : Person) :
    heard «zedekiah» «nebuchadnezzar» (p::l) ↔ p = «nebuchadnezzar» := by simp [heard,h,a,eq_comm]
theorem merge (l r : List Person) (p : «zedekiah» ∈ l) (q : «nebuchadnezzar» ∈ r) (a : «nebuchadnezzar» ∉ l) (b : «zedekiah» ∉ r) :
    heard «zedekiah» «nebuchadnezzar» (l++r) ∧ ¬heard «zedekiah» «nebuchadnezzar» l ∧ ¬heard «zedekiah» «nebuchadnezzar» r := by
  simp [heard,p,q,a,b]

end Talmud.OathHearing
