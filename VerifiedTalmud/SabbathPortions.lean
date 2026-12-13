import VerifiedTalmud.Catalog
/-! Shabbat 117b:2,11–118a:2. Count in the local unpointed quotation,
then separate the interpretation of "today" from the question whether
a meal was already eaten. The final objection invokes Rabbi Yose's
constant allowance as evidence of a three-meal frame. -/
namespace Talmud.SabbathPortions
open Catalog

def quoted : List String :=
  ["ויאמר","משה","אכלוהו","היום","כי","שבת","היום","לה'","היום","לא","תמצאהו","בשדה"]

def today (words : List String) := (words.filter (· == "היום")).length
def reads (reporter subject : Person) (words : List String) :=
  reporter = «rabbi-yochanan-b-napacha» ∧ subject = «moses» ∧ words = quoted

theorem count_text (words : List String) (h : reads «rabbi-yochanan-b-napacha» «moses» words) :
    today words = 3 := by rw [h.2.2]; rfl

def requiresMeals (p : Option Person) (n : Nat) :=
  (p = none ∧ n = today quoted) ∨ (p = some «rabbi-hidqa» ∧ n = today quoted + 1)

theorem alternatives (p : Option Person) (n : Nat) :
    requiresMeals p n ↔ (p = none ∧ n = 3) ∨ (p = some «rabbi-hidqa» ∧ n = 4) := Iff.rfl

def rescue (p : Option Person) (stage allowed : Nat) :=
  stage ≤ 2 ∧ ((p = none ∧ allowed = 3-stage) ∨ (p = some «rabbi-yose-b-chalafta» ∧ allowed = 3))

theorem excess (s n : Nat) (h : rescue none s n) :
    ∀ k, rescue (some «rabbi-yose-b-chalafta») s k → k-n = s := by
  intro k t
  simp [rescue] at h t; omega

def fits (p : Option Person) (stage eaten : Nat) :=
  ∃ total r, requiresMeals p total ∧ rescue none stage r ∧ total-eaten = r

theorem recover (p : Option Person) (s e : Nat) :
    fits p s e ↔ s ≤ 2 ∧ ((p = none ∧ e = s) ∨ (p = some «rabbi-hidqa» ∧ e = s+1)) := by
  constructor
  · rintro ⟨n,r,h,t,k⟩
    simp [rescue] at t
    rcases (alternatives p n).mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨t.1,.inl ⟨rfl,by omega⟩⟩
    · exact ⟨t.1,.inr ⟨rfl,by omega⟩⟩
  · rintro ⟨h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨3,3-e,.inl ⟨rfl,rfl⟩,⟨h,.inl ⟨rfl,rfl⟩⟩,rfl⟩
    · exact ⟨4,3-s,.inr ⟨rfl,rfl⟩,⟨h,.inl ⟨rfl,rfl⟩⟩,by omega⟩

theorem rival_accounts (s : Nat) (h : s ≤ 2) :
    fits none s s ∧ fits (some «rabbi-hidqa») s (s+1) := by simp [recover,h]

theorem common_meal_impossible (s e : Nat) :
    ¬ (fits none s e ∧ fits (some «rabbi-hidqa») s e) := by
  simp [recover]; omega

theorem night (p : Option Person) :
    fits p 0 0 ↔ p = none := by simp [recover]

theorem frame (p : Option Person) :
    (∃ n, requiresMeals p n ∧ ∀ s, s ≤ 2 → rescue (some «rabbi-yose-b-chalafta») s n) ↔
    p = none := by
  constructor
  · rintro ⟨n,h,k⟩
    have t := k 0 (by decide)
    simp [rescue] at t
    rw [alternatives,t] at h; simpa using h
  · rintro rfl; exact ⟨3,.inl ⟨rfl,rfl⟩,fun _ t => ⟨t,.inr ⟨rfl,rfl⟩⟩⟩
end Talmud.SabbathPortions
