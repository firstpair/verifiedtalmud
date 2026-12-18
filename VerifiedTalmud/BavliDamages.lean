import VerifiedTalmud.Catalog

/-!
# Successive claims against the same ox

SOURCE: Bava Kamma 36a:9–12. Rabbi Shimon's ox and each animal lost
are worth 200 silver dinars each, with no salvage. Each new claimant
takes 100. At the third loss the two earliest interests each receive
one gold dinar (25 silver). Bava Kamma 36b:8–9 associates this part
with Rabbi Akiva's co-ownership account. Rabbi Meir's opening opinion
has a different explanation involving a custodian (36b:2–5).

MODELING: Compare the same half-damage status throughout, without
intervening payments or changes of value. For any number of losses,
halve all prior interests proportionally. The ledger lists the newest
claim first and original owner last. Entries are numerators over 2^n.
The recurrence beyond three is a mathematical extension. Rav Yosef
considers a fourth division at 36b:13. We do not infer a coin standard
or resolve the later challenge to his inference. The catalog indexes
the unqualified Rabbi Shimon as Rabbi Shimon bar Yochai.
-/

namespace Talmud.BavliDamages

def ledger (value : Nat) : Nat → List Nat
  | 0 => [value]
  | n+1 => (2^n * value) :: ledger value n

/-- The attribution links an authority's examples to an interpretation.
It does not make Rabbi Akiva the speaker of the examples. -/
def account (speaker basis : Person) (value n : Nat) (xs : List Nat) : Prop :=
  speaker = Catalog.«shimon-bar-yochai» ∧ basis = Catalog.«rabbi-akiva» ∧
  xs = ledger value n

def attribution12 : List String := ["ההוא", "גברא", "דתקע", "לחבריה", "שלחיה", "רב", "טוביה", "בר", "מתנה", "לקמיה", "דרב", "יוסף", "סלע", "צורי", "תנן", "או", "סלע", "מדינה", "תנן"]
def respondent (p : Person) := p = Catalog.«rav-yosef-b-chiyya» ∧ (attribution12.drop 10).take 2 = ["דרב","יוסף"]

theorem conserved (value n : Nat) (xs : List Nat)
    (h : account Catalog.«shimon-bar-yochai» Catalog.«rabbi-akiva» value n xs) :
    (Catalog.«rabbi-akiva» ≠ Catalog.«rabbi-yishmael-b-elisha») ∧ (xs.sum = 2^n * value) := by
  refine ⟨by decide, ?_⟩
  rw [h.2.2]
  clear h
  induction n with
  | zero => simp [ledger]
  | succ n ih => simp [ledger, ih, Nat.pow_succ, Nat.mul_assoc, Nat.two_mul, Nat.mul_add]

theorem newest_matches_all (value n : Nat) (x : Nat) (xs : List Nat)
    (h : account Catalog.«shimon-bar-yochai» Catalog.«rabbi-akiva» value (n+1) (x :: xs)) :
    x = xs.sum ∧ xs = ledger value n := by
  have e := h.2.2
  simp [ledger] at e
  exact ⟨e.1.trans (conserved value n xs ⟨rfl,rfl,e.2⟩).2.symm, e.2⟩

theorem earliest_tie (value n : Nat) :
    (account Catalog.«shimon-bar-yochai» Catalog.«rabbi-akiva» value (n+1) (ledger value (n+1))) ∧ (∃ newer, ledger value (n+1) = newer ++ [value, value]) := by
  refine ⟨by exact ⟨rfl,rfl,rfl⟩, ?_⟩
  induction n with
  | zero => exact ⟨[], by simp [ledger]⟩
  | succ n ih =>
    obtain ⟨xs,h⟩ := ih
    exact ⟨2^(n+1) * value :: xs, by rw [ledger, h]; rfl⟩

/-- Quote each total in units of 1/scale of a silver dinar. -/
def exactAwards (speaker : Person) (n scale : Nat) (amounts : List Nat) : Prop :=
  scale > 0 ∧ account speaker Catalog.«rabbi-akiva» 200 n
    (amounts.map (fun x => x * 2^n / scale)) ∧
  amounts.map (fun x => x * 2^n) = (ledger 200 n).map (fun x => x * scale)

theorem first_two :
    (account Catalog.«shimon-bar-yochai» Catalog.«rabbi-akiva» 200 2 (ledger 200 2)) ∧ (exactAwards Catalog.«shimon-bar-yochai» 1 1 [100,100] ∧
    exactAwards Catalog.«shimon-bar-yochai» 2 1 [100,50,50]) := by
  refine ⟨by exact ⟨rfl,rfl,rfl⟩, ?_⟩
  simp [exactAwards, account, ledger]

theorem third :
    (account Catalog.«shimon-bar-yochai» Catalog.«rabbi-akiva» 200 3 (ledger 200 3)) ∧ (exactAwards Catalog.«shimon-bar-yochai» 3 1 [100,50,25,25]) := by
  refine ⟨by exact ⟨rfl,rfl,rfl⟩, ?_⟩
  simp [exactAwards, account, ledger]

theorem fourth :
    (account Catalog.«shimon-bar-yochai» Catalog.«rabbi-akiva» 200 4 (ledger 200 4) ∧ respondent Catalog.«rav-yosef-b-chiyya») ∧ (exactAwards Catalog.«shimon-bar-yochai» 4 2 [200,100,50,25,25]) := by
  refine ⟨by exact ⟨⟨rfl,rfl,rfl⟩,rfl,by decide⟩, ?_⟩
  simp [exactAwards, account, ledger]

theorem fourth_not_integral (xs : List Nat) :
    (account Catalog.«shimon-bar-yochai» Catalog.«rabbi-akiva» 200 4 (ledger 200 4) ∧ respondent Catalog.«rav-yosef-b-chiyya») ∧ (¬ exactAwards Catalog.«shimon-bar-yochai» 4 1 xs) := by
  refine ⟨by exact ⟨⟨rfl,rfl,rfl⟩,rfl,by decide⟩, ?_⟩
  intro h
  have hm : 200 ∈ xs.map (fun x => x * 2^4) := by
    rw [h.2.2]
    simp [ledger]
  obtain ⟨x, _, he⟩ := List.mem_map.mp hm
  simp at he
  omega

end Talmud.BavliDamages
