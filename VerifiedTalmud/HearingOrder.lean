import VerifiedTalmud.Catalog
/-! Shevuot 30a:13–30b:1. MODEL: the first reading of Rav
Yosef's message to Rav Nahman is modeled as stable promotion of a
single case. A list records pending litigants, not rulings. The
alternative involving judicial discretion is left separate. -/
namespace Talmud.HearingOrder
open Catalog

def move (sender judge : Person) (x : Person) (line : List Person) :=
  if sender = «rav-yosef-b-chiyya» ∧ judge = «rav-nachman-b-yaakov» ∧ x ∈ line then x :: line.erase x else line

theorem first (line : List Person) (h : «rav-ulla-b-rav-ilai» ∈ line) :
    (move «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» «rav-ulla-b-rav-ilai» line).head? = some «rav-ulla-b-rav-ilai» := by simp [move,h]

theorem preserves (line : List Person) :
    (move «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» «rav-ulla-b-rav-ilai» line).Perm line := by
  by_cases h : «rav-ulla-b-rav-ilai» ∈ line
  · simp only [move,h,and_self,↓reduceIte]
    exact (List.perm_cons_erase h).symm
  · simp [move,h]

theorem size (line : List Person) :
    (move «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» «rav-ulla-b-rav-ilai» line).length = line.length :=
  (preserves line).length_eq

theorem stable (before after : List Person) (h : «rav-ulla-b-rav-ilai» ∉ before) :
    move «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» «rav-ulla-b-rav-ilai» (before ++ «rav-ulla-b-rav-ilai» :: after) = «rav-ulla-b-rav-ilai» :: (before ++ after) := by
  simp [move,List.erase_append_right _ h]

theorem other_cases (line : List Person) :
    (move «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» «rav-ulla-b-rav-ilai» line).erase «rav-ulla-b-rav-ilai» = line.erase «rav-ulla-b-rav-ilai» := by
  by_cases h : «rav-ulla-b-rav-ilai» ∈ line <;> simp [move,h]

theorem repeat_request (line : List Person) :
    move «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» «rav-ulla-b-rav-ilai» (move «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» «rav-ulla-b-rav-ilai» line) = move «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» «rav-ulla-b-rav-ilai» line := by
  by_cases h : «rav-ulla-b-rav-ilai» ∈ line <;> simp [move,h]

theorem no_case (line : List Person) (h : «rav-ulla-b-rav-ilai» ∉ line) :
    move «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» «rav-ulla-b-rav-ilai» line = line := by simp [move,h]

theorem outcomes (line : List Person) (verdict : Person → Bool) :
    ((move «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» «rav-ulla-b-rav-ilai» line).map verdict).Perm (line.map verdict) :=
  (preserves line).map verdict

theorem different_ulla :
    move «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» «rav-ulla-b-rav-ilai» [«ulla»,«rav-ulla-b-rav-ilai»] = [«rav-ulla-b-rav-ilai»,«ulla»] ∧ move «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» «rav-ulla-b-rav-ilai» [«ulla»] = [«ulla»] := by
  unfold move; decide

end Talmud.HearingOrder
