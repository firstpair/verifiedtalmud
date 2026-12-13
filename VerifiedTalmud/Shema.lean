import VerifiedTalmud.Person

/-!
# Evening Shema, Mishnah Berakhot 1:1

SOURCE: The common opening is when priests enter to eat terumah. The passage
distinguishes a midnight safeguard from the remaining duty before dawn.
We omit the sacrificial parallels and any astronomical calculation.
-/

namespace Talmud.Shema

/-- MODELING: ordered ticks on one timeline, with no fixed watch length. -/
structure Night where
  opening : Nat
  firstWatchEnd : Nat
  midnight : Nat
  dawn : Nat
  starts : opening < firstWatchEnd
  early : firstWatchEnd < midnight
  late : midnight < dawn

example : Nonempty Night := ⟨⟨0, 4, 6, 12, by decide, by decide, by decide⟩⟩

/-- DISPUTE: the three stated deadlines for recitation. -/
inductive Rule
  | firstWatch | midnight | dawn
  deriving DecidableEq, Repr

/-- SOURCE: the middle opinion belongs to the Sages collectively. -/
def speaker : Rule → Option Person
  | .firstWatch => some .eliezer
  | .midnight => none
  | .dawn => some .gamliel

def deadline (n : Night) : Rule → Nat
  | .firstWatch => n.firstWatchEnd
  | .midnight => n.midnight
  | .dawn => n.dawn

/-- MODELING: include the opening, exclude the deadline. This measures
compliance with the stated time, not whether late recitation is valid. -/
def onTime (n : Night) (r : Rule) (t : Nat) : Prop :=
  n.opening ≤ t ∧ t < deadline n r

theorem onTime_mono (n : Night) (r s : Rule) (t : Nat)
    (h : deadline n r ≤ deadline n s) (ht : onTime n r t) :
    onTime n s t :=
  ⟨ht.1, Nat.lt_of_lt_of_le ht.2 h⟩

theorem all_windows_iff_first_watch (n : Night) (t : Nat) :
    (∀ r, onTime n r t) ↔ onTime n .firstWatch t := by
  refine ⟨fun h => h .firstWatch, fun h r => onTime_mono n .firstWatch r t ?_ h⟩
  cases r
  · exact Nat.le_refl _
  · exact Nat.le_of_lt n.early
  · exact Nat.le_of_lt (Nat.lt_trans n.early n.late)

/-- SOURCE: in Rabban Gamliel's answer to his sons, a person who has
not yet recited must still do so before dawn. -/
def stillOwed (n : Night) (t : Nat) (alreadyRead : Bool) : Prop :=
  alreadyRead = false ∧ onTime n .dawn t

theorem missed_safeguard_iff (n : Night) (t : Nat) :
    (stillOwed n t false ∧ ¬ onTime n .midnight t) ↔
    n.midnight ≤ t ∧ t < n.dawn := by
  constructor
  · rintro ⟨⟨_, hstart, hend⟩, hmiss⟩
    exact ⟨Nat.le_of_not_gt (fun h => hmiss ⟨hstart, h⟩), hend⟩
  · rintro ⟨hmid, hend⟩
    have hstart := Nat.le_trans (Nat.le_of_lt (Nat.lt_trans n.starts n.early)) hmid
    exact ⟨⟨rfl, hstart, hend⟩, fun h => Nat.not_lt_of_ge hmid h.2⟩

theorem midnight_boundary (n : Night) :
    stillOwed n n.midnight false ∧ ¬ onTime n .midnight n.midnight :=
  (missed_safeguard_iff n n.midnight).mpr ⟨Nat.le_refl _, n.late⟩

theorem dawn_boundary (n : Night) : ¬ stillOwed n n.dawn false :=
  fun h => Nat.lt_irrefl n.dawn h.2.2

/-- Both named speakers have distinct deadlines on every modeled night. -/
theorem named_deadlines (n : Night) (r s : Rule)
    (hr : speaker r = some .eliezer) (hs : speaker s = some .gamliel) :
    deadline n r < deadline n s := by
  have er : r = .firstWatch := by
    cases r <;> first | rfl | contradiction
  have gs : s = .dawn := by
    cases s <;> first | rfl | contradiction
  rw [er, gs]
  exact Nat.lt_trans n.early n.late

end Talmud.Shema
