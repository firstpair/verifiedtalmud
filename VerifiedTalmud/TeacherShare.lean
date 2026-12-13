import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 2:11:2. Meir, Judah and Yose on who counts as a teacher.
MODEL: interpret most as strict majority on an additive measure of
instruction. First teaching and explanation are independent inputs.
-/
namespace Talmud.TeacherShare
open Catalog

def teacher (view : Person) (first explained : Prop) (part total : Nat) :=
  (view = «rabbi-meir» ∧ first) ∨ (view = «rabbi-yehudah-b-ilai» ∧ total < 2*part) ∨
  (view = «rabbi-yose-b-chalafta» ∧ explained)

theorem exclusiveMajority (a b t : Nat) (sum : a+b≤t) (f g e j : Prop)
    (h : teacher «rabbi-yehudah-b-ilai» f e a t) :
    ¬teacher «rabbi-yehudah-b-ilai» g j b t := by
  simp [teacher,«rabbi-yehudah-b-ilai»,«rabbi-meir»,«rabbi-yose-b-chalafta»] at *
  omega

theorem half (n : Nat) (f e : Prop) :
    (teacher «rabbi-meir» f e n (2*n) ∧ teacher «rabbi-yose-b-chalafta» f e n (2*n) ∧
       ¬teacher «rabbi-yehudah-b-ilai» f e n (2*n)) ↔ f ∧ e := by
  simp [teacher,«rabbi-yehudah-b-ilai»,«rabbi-meir»,«rabbi-yose-b-chalafta»]

theorem extraStudy (part total extra : Nat) (f e : Prop) :
    teacher «rabbi-yehudah-b-ilai» f e (part+extra) (total+extra) ↔
      total < 2*part+extra := by
  simp [teacher,«rabbi-yehudah-b-ilai»,«rabbi-meir»,«rabbi-yose-b-chalafta»]
  omega

end Talmud.TeacherShare
