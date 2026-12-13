import VerifiedTalmud.Catalog

/-! Sanhedrin 21a:9–17, Jerusalem Sanhedrin 2:6:2.
'Mother' means a position in the Hebron enumeration. Resolve a name
through an explicit map when counting distinct women. The chronology
is a separate test of Rav's proposed identification. -/
namespace Talmud.Hebron
open Catalog

def children := [(amnon,ahinoam), (kilav,abigail), (absalom,«maacah-mother-of-absalom»),
  (adoniah,haggith), (shephatiah,abital), (ithream,eglah)]
def mothers := children.map Prod.snd

theorem distinct : (children.map Prod.fst).Nodup ∧ mothers.Nodup ∧
    mothers.length = 6 := by decide

def born (son mother : Person) := (son,mother) ∈ children

theorem first_half (p : Person) :
    (born p ahinoam ↔ p = amnon) ∧ (born p abigail ↔ p = kilav) ∧
    (born p «maacah-mother-of-absalom» ↔ p = absalom) := by
  simp [born, children, Person.mk.injEq, ahinoam, abigail, «maacah-mother-of-absalom»,
    haggith, abital, eglah]

theorem second_half (p : Person) :
    (born p haggith ↔ p = adoniah) ∧ (born p abital ↔ p = shephatiah) ∧
    (born p eglah ↔ p = ithream) := by
  simp [born, children, Person.mk.injEq, ahinoam, abigail, «maacah-mother-of-absalom»,
    haggith, abital, eglah]

def resolve (asName p : Person) := if p = eglah then asName else p

theorem extra_name (asName : Person) :
    mikhal ∈ mothers.map (resolve asName) ↔ asName = mikhal := by
  simp [mothers, children, resolve, mikhal, ahinoam, abigail,
    «maacah-mother-of-absalom», haggith, abital, eglah, eq_comm]

theorem independent_count : (mikhal :: mothers).Nodup ∧
    (mikhal :: mothers).length = 7 ∧
    ¬(mikhal :: mothers.map (resolve mikhal)).Nodup := by
  exact ⟨by decide, by decide, fun h => (List.nodup_cons.mp h).1 ((extra_name _).mpr rfl)⟩

theorem ravs_count : (mothers.map (resolve mikhal)).Nodup ∧
    (mothers.map (resolve mikhal)).length = 6 ∧
    (ithream,mikhal) ∈ children.map (fun x => (x.1,resolve mikhal x.2)) := by decide

/-- A birth before the Jerusalem incident and death afterwards. -/
theorem chronology (birth : Person → Person → Nat → Prop)
    (hebron ark death : Nat) (earlier : hebron < ark) (later : ark ≤ death)
    (son : birth mikhal ithream hebron) :
    ¬∀ p t, birth mikhal p t → death ≤ t := by
  intro h
  have := h _ _ son
  omega

theorem interval_reading (hebron ark : Nat) :
    (∃ birth : Person → Person → Nat → Prop,
      birth mikhal ithream hebron ∧
      ∀ p t, birth mikhal p t → t < ark) ↔ hebron < ark := by
  constructor
  · rintro ⟨_,h,k⟩
    exact k _ _ h
  · intro h
    exact ⟨fun m s t => m = mikhal ∧ s = ithream ∧ t = hebron,
      ⟨rfl,rfl,rfl⟩,fun _ _ e => e.2.2.symm ▸ h⟩

inductive Reading where
  | parallel | cumulative | expanded

def total (r : Reading) (base : Nat) :=
  let twice := base + base
  let doubled := twice + twice
  match r with
  | .parallel => twice + base
  | .cumulative => doubled
  | .expanded => doubled + doubled

theorem possibilities (n : Nat) :
    (∃ r, total r mothers.length = n) ↔ n = 18 ∨ n = 24 ∨ n = 48 := by
  rw [distinct.2.2]
  constructor
  · rintro ⟨r,rfl⟩
    cases r <;> decide
  · rintro (rfl|rfl|rfl)
    · exact ⟨.parallel,rfl⟩
    · exact ⟨.cumulative,rfl⟩
    · exact ⟨.expanded,rfl⟩

theorem detect_reading (base : Nat) (pos : 0 < base) (r s : Reading) :
    total r base = total s base ↔ r = s := by
  cases r <;> cases s <;> simp [total] <;> omega

theorem jerusalem_balance (added : Nat) :
    (mothers.map (resolve mikhal)).length + added = total .parallel mothers.length ↔
      added = 12 := by
  rw [List.length_map, distinct.2.2]
  simp [total]
  omega

end Talmud.Hebron
