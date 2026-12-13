import VerifiedTalmud.Catalog

namespace Talmud.PrayerOrder
open Catalog

/- SOURCE: Jerusalem Rosh Hashanah 4:8:1,3.
MODELING: Use event indices to compare the verse sequence reported
by Joshua ben Levi from Alexandri. The order is exegetical. Model
Tahlifa’s support for the Musaf placement separately from the
comparison with Hallel, which concerns other occasions. -/

def order (via source : Person) (shema study prayer musaf judgment : Nat) :=
  via = «rabbi-yehoshua-b-levi» ∧ source = «rabbi-alexandri» ∧
    shema < study ∧ study < prayer ∧ prayer < musaf ∧ musaf < judgment

theorem span (s j : Nat) :
    (∃ t p m, order «rabbi-yehoshua-b-levi» «rabbi-alexandri» s t p m j) ↔ s+4 ≤ j := by
  constructor
  · rintro ⟨t,p,m,h⟩
    unfold order at h
    omega
  · exact fun h => ⟨s+1,s+2,s+3,rfl,rfl,by omega⟩

theorem musafSlots (s m j : Nat) :
    (∃ t p, order «rabbi-yehoshua-b-levi» «rabbi-alexandri» s t p m j) ↔
      s+3 ≤ m ∧ m < j := by
  constructor
  · rintro ⟨_,_,k⟩
    unfold order at k
    omega
  · exact fun h => ⟨s+1,s+2,rfl,rfl,by omega⟩

theorem forced (s t p m j : Nat)
    (h : order «rabbi-yehoshua-b-levi» «rabbi-alexandri» s t p m j) :
    (∀ a b c, order «rabbi-yehoshua-b-levi» «rabbi-alexandri» s a b c j → m = c) ↔
      j = s+4 := by
  unfold order at h
  constructor
  · intro k
    have a := k (s+1) (s+2) (s+3) ⟨rfl,rfl,by omega⟩
    have b := k (s+1) (s+2) (j-1) ⟨rfl,rfl,by omega⟩
    omega
  · intro e a b c g
    unfold order at g
    omega

def placement (speaker : Person) (musaf blast : Nat) :=
  speaker = «rebbi-tahlifa-from-caesarea» ∧ blast = musaf

theorem combined (s t p m j b : Nat)
    (h : order «rabbi-yehoshua-b-levi» «rabbi-alexandri» s t p m j)
    (k : placement «rebbi-tahlifa-from-caesarea» m b) :
    p < b ∧ b < j := by
  unfold order at h
  unfold placement at k
  omega

end Talmud.PrayerOrder
