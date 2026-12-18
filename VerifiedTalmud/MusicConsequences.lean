import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MusicConsequences
open Catalog
set_option autoImplicit false

def correspondence (p : Person) (index : Nat → Nat) := p=«rabbi-yochanan-b-napacha» ∧ (∀ r : Nat, r<5 → index r<4)

def attribution20 : List String := ["אמר", "ר'", "יוחנן", "כל", "השותה", "בארבעה", "מיני", "זמר", "מביא", "חמש", "פורעניות", "לעולם", "שנאמר", "(ישעיהו", "ה,", "יא)", "הוי", "משכימי", "בבקר", "שכר", "ירדפו", "מאחרי", "בנשף", "יין", "ידליקם", "והיה", "כנור", "ונבל", "תוף", "וחליל", "ויין", "משתיהם", "ואת", "פועל", "ה'", "לא", "יביטו"]

def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((attribution20.drop 13).take 1 = ["(ישעיהו"]) else
  false

theorem collision (index : Nat → Nat) (h : correspondence «rabbi-yochanan-b-napacha» index) : (participant «isaiah» = true) ∧
    (∃ a b : Nat, a<b ∧ b<5 ∧ index a=index b) := by
  refine ⟨by decide, ?_⟩
  apply Classical.byContradiction
  intro t
  have a := h.2 0 (by decide)
  have b := h.2 1 (by decide)
  have c := h.2 2 (by decide)
  have d := h.2 3 (by decide)
  have e := h.2 4 (by decide)
  have ne01 : index 0 ≠ index 1 := fun u => t ⟨0,1,by decide,by decide,u⟩
  have ne02 : index 0 ≠ index 2 := fun u => t ⟨0,2,by decide,by decide,u⟩
  have ne12 : index 1 ≠ index 2 := fun u => t ⟨1,2,by decide,by decide,u⟩
  have ne03 : index 0 ≠ index 3 := fun u => t ⟨0,3,by decide,by decide,u⟩
  have ne13 : index 1 ≠ index 3 := fun u => t ⟨1,3,by decide,by decide,u⟩
  have ne23 : index 2 ≠ index 3 := fun u => t ⟨2,3,by decide,by decide,u⟩
  have ne04 : index 0 ≠ index 4 := fun u => t ⟨0,4,by decide,by decide,u⟩
  have ne14 : index 1 ≠ index 4 := fun u => t ⟨1,4,by decide,by decide,u⟩
  have ne24 : index 2 ≠ index 4 := fun u => t ⟨2,4,by decide,by decide,u⟩
  have ne34 : index 3 ≠ index 4 := fun u => t ⟨3,4,by decide,by decide,u⟩
  omega

theorem reverse (index : Nat → Nat) (h : correspondence «rabbi-yochanan-b-napacha» index) (decode : Nat → Nat) : (participant «isaiah» = true) ∧
    (¬(∀ r : Nat, r<5 → decode (index r)=r)) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨a,b,x,y,z⟩ := (collision index h).2
  intro u
  have v := u a (by omega)
  have w := u b y
  grind

end Talmud.MusicConsequences
