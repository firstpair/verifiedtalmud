import VerifiedTalmud.Catalog

/-!
# Megillah 11b:6–12a:4. What does a tally of seventy count?

SOURCE: The Gemara reconstructs two mistaken counts and questions the
second. MODELING: Numbers are relative labels inside this argument,
never absolute dates or claims about historical reign lengths. The
king named Jehoiakim anchors one scale. His name is distinct from
Jehoiachin, whose exile is placed on that scale. We leave the two
references to Darius separate and do not use a shared catalog identity.
-/

namespace Talmud.RoyalYears
open Catalog

/-- Year one of the second count falls in regnal year two. -/
def aligned (ruler anchor : Person) (regnal localYear : Nat) : Prop :=
  ruler = nebuchadnezzar ∧ anchor = jehoiakim ∧ regnal = localYear + 1

theorem common_offset (a b x y : Nat)
    (h : aligned nebuchadnezzar jehoiakim a x)
    (k : aligned nebuchadnezzar jehoiakim b y) :
    b - a = y - x ∧ (a < b ↔ x < y) := by
  rw [h.2.2,k.2.2]
  omega

def exiles (first second : Person) (x y : Nat) : Prop :=
  first = jehoiachin ∧ second = zedekiah ∧ x = 7 ∧ y = 18

theorem paired_labels (a b x y : Nat)
    (h : aligned nebuchadnezzar jehoiakim a x)
    (k : aligned nebuchadnezzar jehoiakim b y)
    (e : exiles jehoiachin zedekiah x y) :
    a = 8 ∧ b = 19 ∧ b - a = 11 := by
  unfold aligned exiles at *
  omega

theorem two_events :
    ∃ a b x y, aligned nebuchadnezzar jehoiakim a x ∧
      aligned nebuchadnezzar jehoiakim b y ∧ exiles jehoiachin zedekiah x y ∧
      a < b ∧ x < y :=
  ⟨8,19,7,18,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,by decide,by decide⟩

/-- The passage combines eight and thirty-seven, then accepts twenty-three
by tradition. This is the arithmetic premise of Belshazzar's calculation. -/
def reigns (ruler captive successor : Person) (a b : Nat) : Prop :=
  ruler = nebuchadnezzar ∧ captive = jehoiachin ∧ successor = «evil-merodach» ∧
    a = 8 + 37 ∧ b = 23

def firstClaim (speaker : Person) (a b own : Nat) : Prop :=
  speaker = belshatzar ∧ a + b + own = 70

theorem first_tally (a b own : Nat)
    (h : reigns nebuchadnezzar jehoiachin «evil-merodach» a b) :
    firstClaim belshatzar a b own ↔ own = 2 := by
  unfold reigns at h
  simp [firstClaim]
  omega

/-- 11b:12 supplies one further year for Belshazzar and five jointly
for Darius and Cyrus. No partition of those five years is assumed. -/
def replacement (king previous persian : Person) (d c own : Nat) : Prop :=
  king = ahasuerus ∧ previous = belshatzar ∧ persian = cyrus ∧
  d + c = 5 ∧ 70 - 8 + (1 + d + c + own) = 70

theorem second_tally (d c own : Nat) :
    replacement ahasuerus belshatzar cyrus d c own ↔ d + c = 5 ∧ own = 2 := by
  simp [replacement]
  omega

theorem division_open :
    ∃ d c d' c', replacement ahasuerus belshatzar cyrus d c 2 ∧
      replacement ahasuerus belshatzar cyrus d' c' 2 ∧ c ≠ c' := by
  refine ⟨1,4,2,3,?_,?_,by decide⟩ <;> unfold replacement <;> decide

theorem second_shortfall (d c own x y : Nat)
    (h : replacement ahasuerus belshatzar cyrus d c own)
    (e : exiles jehoiachin zedekiah x y) :
    (70 - 8 + (1 + d + c + own)) - (y - x) = 59 := by
  unfold replacement exiles at *
  omega

/-- The challenge on 11b:14 shifts a third-year label by eleven.
Rava's answer warns that regnal labels include partial years. -/
theorem nominal_fourteenth (d c own x y : Nat)
    (h : replacement ahasuerus belshatzar cyrus d c own)
    (e : exiles jehoiachin zedekiah x y) :
    own + 1 + (y - x) = 14 := by
  unfold replacement exiles at *
  omega

/-- Count labels rather than reconstruct dates of accession. A shortfall
is measured in arbitrary subdivisions of a full year. -/
def partialYears (teacher king : Person) (unit loss : Nat) : Prop :=
  teacher = rava ∧ king = ahasuerus ∧ 0 < loss ∧ loss ≤ 70*unit

theorem deficit_exact (unit loss added : Nat) (h : partialYears rava ahasuerus unit loss) :
    (70*unit - loss + added ≥ 70*unit) ↔ loss ≤ added := by
  unfold partialYears at h
  omega

theorem nominal_not_elapsed (unit loss : Nat) (h : partialYears rava ahasuerus unit loss) :
    70*unit - loss < 70*unit := by
  unfold partialYears at h
  omega

end Talmud.RoyalYears
