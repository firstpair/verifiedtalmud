import VerifiedTalmud.Catalog
/-! Sanhedrin 82b:11. SOURCE: Rabbi Yohanan counts five
designations in ten words. MODEL: split at three conjunction-bearing forms,
kept with its word. No global equation of personal or tribal names. -/
namespace Talmud.FiveDesignations
open Catalog

def words : List String := ["זמרי", "ובן", "סלוא", "ושאול", "ובן", "הכנענית", "ושלומיאל", "בן", "צורי", "שדי"]
def ending : List String := ["שלומיאל", "בן", "צורי", "שדי"]

def chunks : List String → List (List String)
  | [] => []
  | w :: ws => match chunks ws with
    | [] => [[w]]
    | [] :: rest => [w] :: rest
    | (x :: xs) :: rest =>
      if x ∈ ["ובן","ושאול","ושלומיאל"] then [w] :: (x :: xs) :: rest else (w :: x :: xs) :: rest

theorem faithful (ws : List String) : (chunks ws).flatten=ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold chunks
    cases e : chunks ws with
    | nil => simp [e] at ih; simp [← ih]
    | cons xs rest =>
      rw [e] at ih
      cases xs with
      | nil => simp at ih; simpa using ih
      | cons x xs =>
        simp only [List.flatten_cons,List.cons_append] at ih
        by_cases h : x ∈ ["ובן","ושאול","ושלומיאל"] <;> simp [h,← ih]

def endpoints (speaker : Person) (ws : List String) : Option (Person × Person) :=
  if speaker=«rabbi-yochanan-b-napacha» then
    match (chunks ws).head?, (chunks ws).getLast? with
    | some ["זמרי"], some ["ושלומיאל","בן","צורי","שדי"] => some («zimri»,«shelumiel»)
    | _,_ => none
  else none

theorem sizes : (chunks words).map List.length=[1,2,1,2,4] ∧
    (chunks words).Nodup ∧ (chunks words).length=5 := by decide

theorem identify : endpoints «rabbi-yochanan-b-napacha» words=some («zimri»,«shelumiel») ∧
    ending=["שלומיאל","בן","צורי","שדי"] := by decide

def localReading {α : Type} (f : Person → α) (g : List String → α) :=
  (∀ label ∈ chunks words, g label=f «zimri») ∧ g ["ושלומיאל","בן","צורי","שדי"]=f «shelumiel»

theorem compatible {α : Type} (f : Person → α) :
    (∃ g, localReading f g) ↔ f «zimri»=f «shelumiel» := by
  constructor
  · rintro ⟨g,h,j⟩
    exact (h _ (by decide : ["ושלומיאל","בן","צורי","שדי"] ∈ chunks words)).symm.trans j
  · intro e
    exact ⟨fun _ => f «zimri»,fun _ _ => rfl,e⟩

theorem collision {α : Type} (f : Person → α) (g : List String → α)
    (h : localReading f g) : g ["זמרי"]=g ["ושאול"] ∧ f «zimri»=f «shelumiel» := by
  exact ⟨(h.1 _ (by decide)).trans (h.1 _ (by decide)).symm,(compatible f).mp ⟨g,h⟩⟩

end Talmud.FiveDesignations
