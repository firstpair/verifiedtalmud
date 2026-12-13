import VerifiedTalmud.Catalog

/-! Kiddushin 32a:15–32b:7. Keep the two versions of Rav Ashi's
statement separate. Formalize the conditional boundaries, without
attributing the antecedent to Rav Ashi. Test only the named incidents. -/
namespace Talmud.ForgoneHonor
open Catalog

inductive Rank where | parent | teacher | nasi | king
  deriving DecidableEq
open Rank

def evidence (speaker : Person) (may : Rank → Prop) :=
  (speaker = «rav-chisda» ∧ may parent ∧ ¬ may teacher) ∨
  (speaker = «rav-yosef-b-chiyya» ∧ may teacher)

theorem disputed (may : Rank → Prop) :
    ¬ (evidence «rav-chisda» may ∧ evidence «rav-yosef-b-chiyya» may) := by
  simp [evidence,show «rav-chisda» ≠ «rav-yosef-b-chiyya» by decide,
    show «rav-yosef-b-chiyya» ≠ «rav-chisda» by decide]

inductive Version where | early | revised
open Version

def boundary (speaker : Person) (v : Version) (may : Rank → Prop) :=
  speaker = «rav-ashi» ∧ match v with
  | early => may teacher → ¬ may nasi
  | revised => may nasi → ¬ may king

def precedent (host guest : Person) (may : Rank → Prop) :=
  host = «rabban-gamliel» ∧ guest = «rabbi-yehoshua-b-hananyah» ∧ may nasi

theorem first_challenge (may : Rank → Prop)
    (r : evidence «rav-yosef-b-chiyya» may)
    (h : precedent «rabban-gamliel» «rabbi-yehoshua-b-hananyah» may) :
    ¬ boundary «rav-ashi» early may := by
  have n : «rav-yosef-b-chiyya» ≠ «rav-chisda» := by decide
  exact fun b => b.2 (r.resolve_left (fun a => n a.1)).2 h.2.2

theorem corrected (may : Rank → Prop)
    (h : precedent «rabban-gamliel» «rabbi-yehoshua-b-hananyah» may) :
    boundary «rav-ashi» revised may ↔ ¬ may king := by
  exact ⟨fun b => b.2 h.2.2,fun n => ⟨rfl,fun _ => n⟩⟩

theorem compatible :
    ∃ may, evidence «rav-yosef-b-chiyya» may ∧
      precedent «rabban-gamliel» «rabbi-yehoshua-b-hananyah» may ∧
      boundary «rav-ashi» revised may := by
  exact ⟨(· ≠ king),.inr ⟨rfl,by decide⟩,⟨rfl,rfl,by decide⟩,rfl,fun _ h => h rfl⟩

theorem not_converse (wish : Prop) :
    ∃ may, boundary «rav-ashi» revised may ∧ (may nasi ↔ wish) ∧ ¬ may king := by
  refine ⟨fun r => r = nasi ∧ wish,?_,?_,?_⟩ <;> simp [boundary]

-- Full standing and a lesser sign of respect are distinct in the answer.
inductive Gesture where | rise | acknowledge | neither
  deriving DecidableEq
open Gesture

def appropriate (waived : Prop) (g : Gesture) := g = rise ∨ (waived ∧ g = acknowledge)

theorem remaining (g : Gesture) : appropriate True g ↔ g ≠ neither := by
  cases g <;> simp [appropriate]

theorem difference (g : Gesture) :
    (appropriate True g ∧ ¬ appropriate False g) ↔ g = acknowledge := by
  cases g <;> simp [appropriate]

-- Only standing is directly recorded. Leave lesser gestures unresolved.
def stands (guest : Person) (g : Gesture) :=
  ((guest = «rav-pappa» ∨ guest = «rav-huna-b-r-yehoshua») ∧ g = rise) ∨
  (guest = «rav-pinchas-b-rav-hisda» ∧ g ≠ rise)

theorem conditional_reading (g : Gesture) (h : stands «rav-pinchas-b-rav-hisda» g) :
    appropriate True g ↔ g = acknowledge := by
  have a : «rav-pinchas-b-rav-hisda» ≠ «rav-pappa» := by decide
  have b : «rav-pinchas-b-rav-hisda» ≠ «rav-huna-b-r-yehoshua» := by decide
  simp [stands,a,b] at h
  simp [appropriate,h]

theorem standing_guests (g : Gesture)
    (h : stands «rav-pappa» g ∨ stands «rav-huna-b-r-yehoshua» g) :
    ∀ w, appropriate w g := by
  have a : «rav-pappa» ≠ «rav-pinchas-b-rav-hisda» := by decide
  have b : «rav-huna-b-r-yehoshua» ≠ «rav-pinchas-b-rav-hisda» := by decide
  simp [stands,a,b] at h
  exact fun _ => .inl h

theorem no_standing_underdetermined :
    ∃ a b, stands «rav-pinchas-b-rav-hisda» a ∧ stands «rav-pinchas-b-rav-hisda» b ∧
      appropriate True a ∧ ¬ appropriate True b := by
  exact ⟨acknowledge,neither,.inr ⟨rfl,by decide⟩,.inr ⟨rfl,by decide⟩,
    (remaining _).mpr (by decide),fun h => (remaining _).mp h rfl⟩

end Talmud.ForgoneHonor
