import VerifiedTalmud.Catalog

/-!
# Hezekiah and Isaiah: precedents and grounds for a petition

SOURCE: Berakhot 10a:26–27. Rav Hamnuna presents Hezekiah's appeal to
Elijah visiting Ahab and Isaiah's appeal to Jehoram son of Ahab visiting
Elisha. The command to visit the sick supplies an independent reason.
The witness gives no ordinal for Rav Hamnuna. We do not select one.

MODELING: Each cited episode records the direction of a visit, without
making the converse direction impossible on some other occasion. We
test the two proposed analogies for a meeting with one visitor. The
independent instruction overrides either proposed default in the model.

SOURCE: Berakhot 10b:11–13. Rabbi Yohanan reports Rabbi Yosei ben Zimra's
contrast between the merit invoked and the merit cited in response.
The examples invoke Moses' plea naming Abraham, Isaac and Israel, and
Hezekiah's own conduct. The Hebrew cites II Kings 19:34 for David in the
response. Goldschmidt points to the parallel in Isaiah 37:35.

MODELING: Israel in Exodus 32:13 denotes Jacob. Compare human names only,
without excluding the divine reason also given for protecting the city.
The tests use requests invoking either self alone or others alone. They
do not assign mixed requests a reading, predict outcomes of prayer, or
establish that the narrative comparisons are historical general laws.
-/

namespace Talmud.Hezekiah
open Catalog

inductive Role
  | king | prophet
  deriving DecidableEq

def visitor (king prophet : Person) : Role → Person
  | .king => king
  | .prophet => prophet

/-- A role-preserving analogy transfers the cited visitor's role. -/
def analogy (king prophet guest proposed : Person) : Prop :=
  ∃ r, visitor king prophet r = guest ∧ visitor hezekiah isaiah r = proposed

theorem king_argument (p : Person) :
    analogy ahab elijah elijah p ↔ p = isaiah := by
  constructor
  · rintro ⟨r,hr,hp⟩
    cases r
    · exact False.elim ((by decide : ahab ≠ elijah) hr)
    · exact hp.symm
  · rintro rfl
    exact ⟨.prophet,rfl,rfl⟩

theorem prophet_argument (p : Person) :
    analogy «yehoram-(king-of-israel)» elisha «yehoram-(king-of-israel)» p ↔ p = hezekiah := by
  constructor
  · rintro ⟨r,hr,hp⟩
    cases r
    · exact hp.symm
    · exact False.elim ((by decide : elisha ≠ «yehoram-(king-of-israel)») hr)
  · rintro rfl
    exact ⟨.king,rfl,rfl⟩

theorem incompatible_analogies :
    ¬ ∃ p, analogy ahab elijah elijah p ∧
      analogy «yehoram-(king-of-israel)» elisha «yehoram-(king-of-israel)» p := by
  rintro ⟨p,h₁,h₂⟩
  exact (by decide : isaiah ≠ hezekiah)
    (((king_argument p).mp h₁).symm.trans ((prophet_argument p).mp h₂))

def meeting (king prophet : Person) (defaultRole : Role) (directed : Bool) : Person :=
  if directed then prophet else visitor king prophet defaultRole

theorem resolves_dispute (directed : Bool) :
    (meeting hezekiah isaiah .king directed = meeting hezekiah isaiah .prophet directed) ↔
      directed = true := by
  cases directed <;> decide

theorem cannot_infer_precedence (defaultRole : Role) :
    meeting hezekiah isaiah defaultRole true = isaiah ∧
      (meeting hezekiah isaiah defaultRole false = isaiah ↔ defaultRole = .prophet) := by
  cases defaultRole <;> decide

inductive Merit
  | own | others
  deriving DecidableEq

def appeals (speaker : Person) (names : List Person) : Merit → Prop
  | .own => names = [speaker]
  | .others => names ≠ [] ∧ speaker ∉ names

def attribution (teacher : Person) (f : Merit → Merit) : Prop :=
  teacher = «rabbi-yosei-b-zimra» ∧ f .own = .others ∧ f .others = .own

/-- A proposed rule accounts for both sides of a request and its response. -/
def explains (f : Merit → Merit) (speaker : Person) (request response : List Person) : Prop :=
  ∃ m, appeals speaker request m ∧ appeals speaker response (f m)

theorem moses_constraint (f : Merit → Merit) :
    explains f moses [abraham,isaac,jacob] [moses] ↔ f .others = .own := by
  constructor
  · rintro ⟨m,h,g⟩
    cases m
    · simp [appeals] at h
    · cases e : f .others <;> simp [e, appeals] at g ⊢
  · intro h
    refine ⟨.others, ?_, ?_⟩
    · simp [appeals, moses, abraham, isaac, jacob]
    · rw [h]; rfl

theorem hezekiah_constraint (f : Merit → Merit) :
    explains f hezekiah [hezekiah] [«king-david»] ↔ f .own = .others := by
  constructor
  · rintro ⟨m,h,g⟩
    cases m
    · cases e : f .own <;> simp [e, appeals, hezekiah, «king-david»] at g ⊢
    · simp [appeals] at h
  · intro h
    refine ⟨.own, rfl, ?_⟩
    rw [h]
    simp [appeals, hezekiah, «king-david»]

theorem two_examples_determine_rule (f : Merit → Merit) :
    (explains f moses [abraham,isaac,jacob] [moses] ∧
      explains f hezekiah [hezekiah] [«king-david»]) ↔
      attribution «rabbi-yosei-b-zimra» f := by
  rw [moses_constraint, hezekiah_constraint]
  simp [attribution, and_comm]

theorem one_example_insufficient :
    ∃ f, explains f moses [abraham,isaac,jacob] [moses] ∧
      ¬ explains f hezekiah [hezekiah] [«king-david»] := by
  refine ⟨fun _ => .own, ?_⟩
  rw [moses_constraint, hezekiah_constraint]
  simp

theorem no_fixed_point (f : Merit → Merit) (h : attribution «rabbi-yosei-b-zimra» f)
    (m : Merit) : f m ≠ m ∧ f (f m) = m := by
  cases m <;> simp [h.2.1, h.2.2]

end Talmud.Hezekiah
