import VerifiedTalmud.Catalog

namespace Talmud.VowAuthority
open Catalog

/- SOURCE: Jerusalem Nedarim 10:8:1–2,4. Assume a vow heard
as made, no loss of speech, a common day length and a day
starting at tick zero. The upper endpoint is exclusive. -/
def limitRule (speaker : Option Person) (day heard now : Nat) :=
  heard ≤ now ∧
  ((speaker = none ∧ now < day) ∨
    ((speaker = some «rabbi-yose-b-yehudah» ∨ speaker = some «rabbi-elazar-b-shimon») ∧
      now < heard + day))

theorem common_window (day heard now : Nat) :
    (limitRule none day heard now ∧
      limitRule (some «rabbi-yose-b-yehudah») day heard now ∧
      limitRule (some «rabbi-elazar-b-shimon») day heard now) ↔
    heard ≤ now ∧ now < day := by
  simp [limitRule]
  omega

theorem additional_time (day heard now : Nat) (h : heard < day) :
    (limitRule (some «rabbi-yose-b-yehudah») day heard now ∧ ¬ limitRule none day heard now) ↔
      day ≤ now ∧ now < day + heard := by
  simp [limitRule]
  omega

theorem sabbath_opening (day heard : Nat) (h : heard < day) :
    (∀ now, limitRule (some «rabbi-elazar-b-shimon») day heard now ↔
      limitRule none day heard now) ↔ heard = 0 := by
  constructor
  · intro k
    have v := k day
    simp [limitRule] at v
    omega
  · rintro rfl now
    simp [limitRule]

theorem next_night (day heard : Nat) (h : heard < day) :
    (∃ now, day ≤ now ∧ limitRule (some «rabbi-yose-b-yehudah») day heard now) ↔
      0 < heard := by
  constructor
  · rintro ⟨now,k,a⟩
    simp [limitRule] at a
    omega
  · exact fun k => ⟨day,Nat.le_refl _,(additional_time _ _ _ h |>.mpr ⟨Nat.le_refl _,by omega⟩).1⟩

/- 10:8:4–5. Compare the two roles, with time, jurisdiction
and all other prerequisites separately assumed. -/
inductive Role where | husband | elder
  deriving DecidableEq
inductive Words where | annul | deny
  deriving DecidableEq
open Role Words

def phrase (reporter teacher : Person) (r : Role) (w : Words) :=
  reporter = «rabbi-abahu» ∧ teacher = «rabbi-yochanan-b-napacha» ∧
  ((r = husband ∧ w = annul) ∨ (r = elder ∧ w = deny))

def onSabbath (r : Role) (needed : Bool) := r = husband ∨ needed = true

theorem no_shared_formula (w : Words) :
    phrase «rabbi-abahu» «rabbi-yochanan-b-napacha» husband w ↔
    ¬ phrase «rabbi-abahu» «rabbi-yochanan-b-napacha» elder w := by
  cases w <;> simp [phrase]

theorem both_routes (needed : Bool) :
    (∀ r, ∃ w, onSabbath r needed ∧
      phrase «rabbi-abahu» «rabbi-yochanan-b-napacha» r w) ↔ needed = true := by
  constructor
  · intro h
    obtain ⟨_,a,_⟩ := h elder
    simpa [onSabbath] using a
  · intro k r
    cases r
    · exact ⟨annul,Or.inl rfl,by simp [phrase]⟩
    · exact ⟨deny,Or.inr k,by simp [phrase]⟩

/- 10:8:10. Limit scope to the two lists. The shorter account
does not explicitly name independent adjudication, so allow both
answers for its omission. Its request concerning blemishes is
read as a new subject in the short account. -/
inductive Topic where | vows | stains | soleJudge | visible | hidden
  deriving DecidableEq
open Topic
def grant (appointing appointee : Person) (reporter : Option Person) (u : Bool) (t : Topic) :=
  appointing = rabi ∧ appointee = rav ∧
    ((reporter = none ∧ (t = vows ∨ t = stains ∨ (u = true ∧ t = soleJudge))) ∨
    (reporter = some «rebbi-yose-b-rebbu-abun» ∧ t ≠ hidden))

theorem certain_difference (t : Topic) :
    (∀ u, grant rabi rav (some «rebbi-yose-b-rebbu-abun») u t ∧
      ¬ grant rabi rav none u t) ↔ t = visible := by
  constructor
  · intro h
    have k := h true
    cases t <;> simp_all [grant]
  · rintro rfl u
    simp [grant]

theorem common_subjects (t : Topic) :
    (∀ u, grant rabi rav (some «rebbi-yose-b-rebbu-abun») u t ∧
      grant rabi rav none u t) ↔ t = vows ∨ t = stains := by
  constructor
  · intro h
    have k := h false
    cases t <;> simp_all [grant]
  · rintro (rfl|rfl) u <;> simp [grant]

/- 10:8:11. The first citation specifies "until his return."
The alternative praises the willingness to admit ignorance.
Silence on duration leaves the expiry clause unevidenced.
Model evidential entailment, not revocation of an appointment. -/
def alternative (reporter subject : Person) (praise : Bool) (_expiry : Bool) :=
  reporter = «rebbi-abba-b-zamina» ∧ subject = «rabbi-chiyya-b-abba» ∧ praise = true

def temporal (subject : Person) (expires : Bool) (back now : Nat) :=
  subject = «rabbi-chiyya-b-abba» ∧ (expires = true → now < back)

theorem letter_silent (e : Bool) (back now : Nat) (h : back ≤ now) :
    alternative «rebbi-abba-b-zamina» «rabbi-chiyya-b-abba» true e ∧
    (temporal «rabbi-chiyya-b-abba» e back now ↔ e = false) := by
  cases e <;> simp [alternative,temporal,Nat.not_lt_of_ge h]

theorem letter_boundary (back now : Nat) :
    (∀ e, alternative «rebbi-abba-b-zamina» «rabbi-chiyya-b-abba» true e →
      temporal «rabbi-chiyya-b-abba» e back now) ↔ now < back := by
  constructor
  · intro k
    exact (k true ⟨rfl,rfl,rfl⟩).2 rfl
  · exact fun h _ _ => ⟨rfl,fun _ => h⟩

end Talmud.VowAuthority
