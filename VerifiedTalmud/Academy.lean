import VerifiedTalmud.Catalog

/-! Horayot 13b:11–14a:6. The counterfactual offices never take
effect in the account. Decode the two expressions only in this
episode. The unresolved questions do not receive rulings here. -/
namespace Talmud.Academy
open Catalog

inductive Office where
  | nasi | court | sage
  deriving DecidableEq
open Office

def original : Office → Person
  | nasi => «rabban-shimon-b-gamliel-(ii)»
  | court => «rabbi-natan-habavli»
  | sage => «rabbi-meir»

def plan : Office → Option Person
  | nasi => some «rabbi-natan-habavli»
  | court => some «rabbi-meir»
  | sage => none

theorem proposed (p : Person) :
    (∃ old new, original old = p ∧ plan new = some p ∧ old ≠ new) ↔
      p = «rabbi-meir» ∨ p = «rabbi-natan-habavli» := by
  constructor
  · rintro ⟨_,j,_,h,_⟩
    cases j <;> simp [plan] at h
    · exact .inr h.symm
    · exact .inl h.symm
  · rintro (rfl|rfl)
    · exact ⟨sage,court,rfl,rfl,by decide⟩
    · exact ⟨court,nasi,rfl,rfl,by decide⟩

theorem displaced (p : Person) :
    ((∃ i, original i = p) ∧ ∀ j, plan j ≠ some p) ↔
      p = «rabban-shimon-b-gamliel-(ii)» := by
  constructor
  · rintro ⟨⟨i,rfl⟩,h⟩
    cases i
    · rfl
    · exact False.elim (h nasi rfl)
    · exact False.elim (h court rfl)
  · rintro rfl
    exact ⟨⟨nasi,rfl⟩,by intro j; cases j <;> decide⟩

inductive Label where
  | others | someSay
  deriving DecidableEq
open Label

def localAuthor : Label → Person
  | others => «rabbi-meir»
  | someSay => «rabbi-natan-habavli»

theorem local_key (l : Label) (p : Person) :
    localAuthor l = p ↔
    (l = others ∧ p = «rabbi-meir») ∨ (l = someSay ∧ p = «rabbi-natan-habavli») := by
  cases l <;> simp [localAuthor,eq_comm]

theorem labels_and_offices (p : Person) :
    (∃ l, localAuthor l = p) ↔ ∃ old new, original old = p ∧ plan new = some p ∧ old ≠ new := by
  rw [proposed]
  constructor
  · rintro ⟨l,rfl⟩
    cases l
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl|rfl)
    · exact ⟨others,rfl⟩
    · exact ⟨someSay,rfl⟩

theorem domain_limit :
    ∃ author : Bool → Label → Person,
      (∀ l, author true l = localAuthor l) ∧
      author false others ≠ «rabbi-meir» ∧ author false someSay ≠ «rabbi-natan-habavli» := by
  exact ⟨fun here l => if here then localAuthor l else localAuthor
    (match l with | others => someSay | someSay => others),
    fun _ => rfl, by decide, by decide⟩

/-- Israeli reply and actual order in the Babylonian academy. -/
def preferred (breadth : Bool) :=
  if breadth then «rav-yosef-b-chiyya» else «rabbah-b-nachmani»

def appointment (breadth accepts : Bool) :=
  if accepts then preferred breadth else preferred (!breadth)

theorem refusal (accepts : Bool) :
    (preferred true = «rav-yosef-b-chiyya» ∧
     appointment true accepts = «rabbah-b-nachmani») ↔ accepts = false := by
  cases accepts <;> decide

theorem outcome_ambiguous (breadth accepts : Bool) :
    appointment breadth accepts = «rabbah-b-nachmani» ↔ breadth ≠ accepts := by
  cases breadth <;> cases accepts <;> decide

theorem succession (year : Nat) :
    (if year < 22 then «rabbah-b-nachmani» else «rav-yosef-b-chiyya») =
      preferred true ↔ 22 ≤ year := by
  have d : «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» := by decide
  by_cases h : year < 22 <;> simp [h,preferred,d] <;> omega

/-- Parameterize the fourth participant. The forms "bar Mattana" and
"bar Rav Mattana" in the adjacent reports are not unified by fiat. -/
def seated (fourth p : Person) :=
  p = abaye ∨ p = rava ∨ p = «rav-zera» ∨ p = fourth

def wins (fourth : Person) (refuted : Person → Prop) (p : Person) :=
  seated fourth p ∧ ¬refuted p

theorem unique_head (fourth : Person) (refuted : Person → Prop)
    (a : ¬refuted abaye) (r : refuted rava) (z : refuted «rav-zera») (m : refuted fourth)
    (p : Person) : wins fourth refuted p ↔ p = abaye := by
  unfold wins seated
  grind

theorem second_survivor (fourth : Person) (refuted : Person → Prop)
    (a : ¬refuted abaye) (z : ¬refuted «rav-zera») :
    ¬∃ p, ∀ q, wins fourth refuted q ↔ q = p := by
  rintro ⟨p,h⟩
  have e := (h abaye).mp ⟨.inl rfl,a⟩
  have f := (h «rav-zera»).mp ⟨.inr (.inr (.inl rfl)),z⟩
  exact (by decide : abaye ≠ «rav-zera») (e.trans f.symm)

end Talmud.Academy
