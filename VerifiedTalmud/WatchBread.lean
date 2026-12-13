import VerifiedTalmud.Catalog

/-!
Sukkah 56a:15–56b:1, Jerusalem Sukkah 5:8:1–5.
The Sabbath between ordinary watches is distinct from a festival
boundary. The door-closing interpretation compares the two shares.
The request for five loaves and the amount held are separate data.
-/
namespace Talmud.WatchBread
open Catalog

def shares (p : Option Person) (enter leave : Nat) :=
  enter + leave = 12 ∧ enter = leave + (if p = some «rabbi-yehudah-b-ilai» then 2 else 0)

theorem exact_split (i o : Nat) :
    (shares none i o ↔ i = 6 ∧ o = 6) ∧
    (shares (some «rabbi-yehudah-b-ilai») i o ↔ i = 7 ∧ o = 5) := by
  simp [shares]
  omega

theorem net_transfer (i o a b : Nat) (h : shares (some «rabbi-yehudah-b-ilai») i o)
    (k : shares none a b) :
    i = a + 1 ∧ o + 1 = b ∧ i - o = 2 := by
  obtain ⟨rfl,rfl⟩ := (exact_split i o).2.mp h
  obtain ⟨rfl,rfl⟩ := (exact_split a b).1.mp k
  decide

/-- A watch enters once and leaves once. Both transitions here
are ordinary Sabbaths and use the same rule. -/
theorem two_weeks (p : Option Person) (a b c d : Nat)
    (h : shares p a b) (k : shares p c d) : a + d = 12 := by
  unfold shares at *
  omega

def prefers (p : Person) (i o a b now later : Nat) :=
  p = abaye ∧ i * now + o * later > a * now + b * later

theorem timing (i o a b now later : Nat)
    (h : shares (some «rabbi-yehudah-b-ilai») i o) (k : shares none a b) :
    prefers abaye i o a b now later ↔ now > later := by
  obtain ⟨rfl,rfl⟩ := (exact_split i o).2.mp h
  obtain ⟨rfl,rfl⟩ := (exact_split a b).1.mp k
  simp [prefers]
  omega

/-- The two-loaf difference in the incoming and outgoing shares
and the two loaves left to a delayed watch are different quantities. -/
theorem not_delayed (i o : Nat)
    (h : shares (some «rabbi-yehudah-b-ilai») i o) :
    i - o = 2 ∧ i + o = 10 + 2 ∧ o ≠ 2 ∧ i ≠ 10 := by
  obtain ⟨rfl,rfl⟩ := (exact_split i o).2.mp h
  decide

def request (via king priest : Person) (amount : Nat) :=
  via = «rebbi-judah-b-titus» ∧ king = «king-david» ∧ priest = ahimelech ∧ amount = 5

theorem enough_either_way (n : Nat)
    (h : request «rebbi-judah-b-titus» «king-david» ahimelech n) :
    (∃ i o, shares none i o ∧ n ≤ o) ∧
    (∃ i o, shares (some «rabbi-yehudah-b-ilai») i o ∧ n ≤ o) := by
  rw [h.2.2.2]
  exact ⟨⟨6,6,(exact_split 6 6).1.mpr ⟨rfl,rfl⟩,by decide⟩,
         ⟨7,5,(exact_split 7 5).2.mpr ⟨rfl,rfl⟩,by decide⟩⟩

theorem exactly_available (n : Nat)
    (h : request «rebbi-judah-b-titus» «king-david» ahimelech n)
    (p : Option Person) (i : Nat) :
    shares p i n ↔ p = some «rabbi-yehudah-b-ilai» ∧ i = 7 := by
  rw [h.2.2.2]
  unfold shares
  split <;> grind

theorem incoming_cannot_match (n : Nat)
    (h : request «rebbi-judah-b-titus» «king-david» ahimelech n)
    (p : Option Person) (i o : Nat) (k : shares p i o) : n < i := by
  rw [h.2.2.2]
  unfold shares at k
  split at k <;> omega

/-- Two explanations of the ordinary northern position. True for
north. We vary approach direction only as a counterfactual test. -/
def north (via : Person) (incoming rightIsNorth : Bool) :=
  if via = «rebbi-hananiah-b-rebbi-hillel» then incoming
  else if via = «rebbi-yose-b-rebbu-abun» then incoming == rightIsNorth else false

theorem same_positions (incoming rightIsNorth : Bool) :
    north «rebbi-hananiah-b-rebbi-hillel» incoming rightIsNorth =
    north «rebbi-yose-b-rebbu-abun» incoming rightIsNorth ↔ rightIsNorth = true := by
  cases incoming <;> cases rightIsNorth <;> decide

theorem incoming_iff (p : Person)
    (h : p = «rebbi-hananiah-b-rebbi-hillel» ∨ p = «rebbi-yose-b-rebbu-abun»)
    (incoming : Bool) : north p incoming true = true ↔ incoming = true := by
  rcases h with rfl|rfl <;> cases incoming <;> decide

end Talmud.WatchBread
