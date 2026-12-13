import VerifiedTalmud.Catalog

namespace Talmud.Pairs
open Catalog

/- SOURCE: Chagigah 16a:18–16b:2. A row is indexed by the two
participants' positions on placing hands on a Festival. For the
last row use Hillel with Shammai after Menahem's departure.
Ordering the rows by view avoids treating the order of names
in the last exchange as a ranking. -/
inductive Row where | first | second | third | fourth | fifth
  deriving DecidableEq
open Row

def member : Row → Bool → Person
  | first, false => «yose-b-yoezer»
  | first, true => «yose-b-yochanan»
  | second, false => «yehoshua-b-perachya»
  | second, true => «nittai-haarbeli»
  | third, false => «yehudah-b-tabbai»
  | third, true => «shimon-b-shetach»
  | fourth, false => «avtalyon»
  | fourth, true => «shemaya-the-teacher»
  | fifth, false => Person.shammai
  | fifth, true => Person.hillel

/-- The comparison varies just the third presidency, the alternative
specified by the Sages. -/
def presiding (authority : Option Person) : Row → Bool
  | first | second => false
  | third => decide (authority ≠ some «rabbi-meir»)
  | fourth | fifth => true

def offices (authority : Option Person) (row : Row) (nasi av : Person) :=
  nasi = member row (presiding authority row) ∧
  av = member row (!presiding authority row)

theorem unique_seat (i j : Row) (a b : Bool)
    (same : member i a = member j b) : i = j ∧ a = b := by
  cases i <;> cases j <;> cases a <;> cases b <;>
    revert same <;> unfold member <;> decide

theorem earlier (p : Option Person) :
    offices p first «yose-b-yoezer» «yose-b-yochanan» ∧
    offices p second «yehoshua-b-perachya» «nittai-haarbeli» ∧
    presiding p first = presiding p second := by
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩

theorem later (p : Option Person) :
    offices p fourth «shemaya-the-teacher» «avtalyon» ∧
    offices p fifth Person.hillel Person.shammai ∧
    presiding p fourth ≠ presiding p first := by
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,by simp [presiding]⟩

theorem office_gap (r : Row) :
    (¬ ∀ n a, offices (some «rabbi-meir») r n a ↔ offices none r n a) ↔
      r = third := by
  cases r <;> simp [offices,presiding]
  refine ⟨«yehudah-b-tabbai»,«shimon-b-shetach»,?_⟩
  unfold member
  decide

theorem reversed_third (n a : Person) (h : offices (some «rabbi-meir») third n a) :
    n = «yehudah-b-tabbai» ∧ a = «shimon-b-shetach» ∧
    offices none third a n ∧ ¬ offices none third n a := by
  simp [offices,presiding,member] at h
  rcases h with ⟨rfl,rfl⟩
  unfold offices presiding member
  decide

def favorable (p : Option Person) :=
  (presiding p first).toNat + (presiding p second).toNat +
  (presiding p third).toNat + (presiding p fourth).toNat + (presiding p fifth).toNat

theorem majority_change :
    favorable (some «rabbi-meir») = 2 ∧ favorable none = 3 ∧
    2 * favorable (some «rabbi-meir») < 5 ∧ 5 < 2 * favorable none := by
  unfold favorable presiding
  decide

/- 16b:8–9. The first argument presumes that the earlier act
was an independent ruling in the Nasi's presence. The response
suggests that even joining a ruling was the point at issue.
Model just the procedural objection raised here. -/
def unobstructed (p : Option Person) (actor colleague : Person) (joining : Bool) :=
  joining = true ∨ ¬ offices p third colleague actor

theorem hearing (joining : Bool) :
    (unobstructed (some «rabbi-meir») «yehudah-b-tabbai» «shimon-b-shetach» joining ∧
     ¬ unobstructed none «yehudah-b-tabbai» «shimon-b-shetach» joining) ↔
      joining = false := by
  cases joining <;> unfold unobstructed offices presiding member <;> decide

theorem no_identification :
    ∃ joining, unobstructed (some «rabbi-meir») «yehudah-b-tabbai» «shimon-b-shetach» joining ∧
      unobstructed none «yehudah-b-tabbai» «shimon-b-shetach» joining :=
  ⟨true,Or.inl rfl,Or.inl rfl⟩

/- 16a:18. A reading of "did not disagree" as equal expressed
views is stronger than absence of a recorded dispute. -/
def noDispute (firstPartner secondPartner : Person) (position : Person → Option Bool) :=
  ∀ v w, position firstPartner = some v → position secondPartner = some w → v = w

theorem silence (f : Person → Option Bool) (h : f Person.hillel = some true) :
    noDispute Person.hillel «menahem-colleague-of-hillel» f ↔
    f «menahem-colleague-of-hillel» = none ∨ f «menahem-colleague-of-hillel» = some true := by
  unfold noDispute
  rw [h]
  cases f «menahem-colleague-of-hillel» with
  | none => simp
  | some v => cases v <;> simp

theorem replacement (f : Person → Option Bool)
    (h : f Person.hillel = some true) (s : f Person.shammai = some false)
    (p : noDispute Person.hillel «menahem-colleague-of-hillel» f) :
    f «menahem-colleague-of-hillel» ≠ f Person.shammai ∧
    ¬ noDispute Person.hillel Person.shammai f := by
  rw [silence f h] at p
  constructor
  · rw [s]
    rcases p with e|e <;> simp [e]
  · exact fun k => Bool.noConfusion (k _ _ h s)

/- 16b:10. The baraita supports Rava by expressly mentioning
royal service. It does not logically exclude an adverse appraisal. -/
def departure (interpreter subject : Person) (service astray : Bool) :=
  subject = «menahem-colleague-of-hillel» ∧
    ((interpreter = rava ∧ service = true) ∨ (interpreter = abaye ∧ astray = true))

theorem limits_of_support (astray : Bool) :
    departure rava «menahem-colleague-of-hillel» true astray ∧
    (departure abaye «menahem-colleague-of-hillel» true astray ↔ astray = true) := by
  cases astray <;> unfold departure <;> decide

end Talmud.Pairs
