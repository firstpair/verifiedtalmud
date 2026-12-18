import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 61b:15,18, 62a:6–8, 62b:3–4. Compare the
Mishnah and two baraitot reported by Rabbi Natan. Keep the reports
separate, and do not turn the schools into individual speakers.
MODELING: Read each stated complement as a minimum for the narrow
procreation question, excluding other obligations. The named
examples use only sons cited in the arguments. The two sisters
are Rav Huna's exegetical premise, not a census. Test the proposed
replacement logic without inferring a duty from Eve's words alone.
Grandchildren are a separate local substitution test.
-/

namespace Talmud.FamilyCounts
open Catalog

def first (reporter : Person) (shammai : Bool) (sons daughters : Nat) :=
  reporter = «rabbi-natan-habavli» ∧
  (if shammai then 2 else 1) ≤ min sons daughters

def second (reporter : Person) (shammai : Bool) (sons daughters : Nat) :=
  reporter = «rabbi-natan-habavli» ∧
  (if shammai then 1 ≤ min sons daughters else 1 ≤ sons + daughters)

def attribution8 : List String := ["תניא", "אידך", "ר'", "נתן", "אומר", "ב\"ש", "אומרים", "זכר", "ונקבה", "ובה\"א", "או", "זכר", "או", "נקבה", "אמר", "רבא", "מ\"ט", "דר'", "נתן", "אליבא", "דב\"ה", "שנא'", "(ישעיהו", "מה,", "יח)", "לא", "תהו", "בראה", "לשבת", "יצרה", "והא", "עבד", "לה", "שבת"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution8.drop 14).take 2 = ["אמר", "רבא"]) else
  if p = «isaiah» then decide ((attribution8.drop 22).take 1 = ["(ישעיהו"]) else
  false

theorem first_dispute (s d : Nat) :
    (first «rabbi-natan-habavli» false s d ∧ ¬ first «rabbi-natan-habavli» true s d) ↔
    min s d = 1 := by
  simp [first]
  omega

theorem second_dispute (s d : Nat) :
    (participant «rava» = true ∧
     participant «isaiah» = true) ∧
    ((second «rabbi-natan-habavli» false s d ∧ ¬ second «rabbi-natan-habavli» true s d) ↔
    (0 < s ∧ d = 0) ∨ (s = 0 ∧ 0 < d)) := by
  refine ⟨by decide, ?_⟩
  simp [second]
  omega

theorem shared_middle (s d : Nat) :
    (participant «rava» = true ∧
     participant «isaiah» = true) ∧
    (first «rabbi-natan-habavli» false s d ↔ second «rabbi-natan-habavli» true s d) := by
  refine ⟨by decide, ?_⟩
  simp [first, second]

theorem reports_change_some_school (s d : Nat) :
    (participant «rava» = true ∧
     participant «isaiah» = true) ∧
    ((∃ sh, ¬ (first «rabbi-natan-habavli» sh s d ↔ second «rabbi-natan-habavli» sh s d)) ↔
    s + d > 0 ∧ min s d < 2) := by
  refine ⟨by decide, ?_⟩
  simp [first, second, Bool.exists_bool]
  omega

theorem four_insufficient_as_total (n : Nat) (h : 4 ≤ n) :
    first «rabbi-natan-habavli» true 2 (n-2) ∧
    ¬ first «rabbi-natan-habavli» true 1 (n-1) ∧ 2+(n-2) = 1+(n-1) := by
  simp [first]
  omega

def citedSon (parent child : Person) :=
  (parent = «moses» ∧ (child = «gershom1» ∨ child = «eliezer-son-of-moses»)) ∨
  (parent = «eve» ∧ (child = «cain» ∨ child = «abel» ∨ child = «seth»))

def two (parent : Person) (counted : Person → Prop) :=
  ∃ x y, citedSon parent x ∧ counted x ∧ citedSon parent y ∧ counted y ∧ x ≠ y

theorem moses_pair (c : Person → Prop) :
    two «moses» c ↔ c «gershom1» ∧ c «eliezer-son-of-moses» := by
  have ne : «moses» ≠ «eve» := by decide
  constructor
  · rintro ⟨x,y,hx,cx,hy,cy,diff⟩
    simp [citedSon,ne] at hx hy
    grind
  · rintro ⟨h₁,h₂⟩
    exact ⟨«gershom1», «eliezer-son-of-moses», Or.inl ⟨rfl,Or.inl rfl⟩, h₁,
      Or.inl ⟨rfl, Or.inr rfl⟩, h₂, by decide⟩

theorem replacement_test (c : Person → Prop) (k : c «cain») :
    two «eve» c ↔ c «abel» ∨ c «seth» := by
  have ne : «eve» ≠ «moses» := by decide
  constructor
  · rintro ⟨x,y,hx,cx,hy,cy,diff⟩
    simp [citedSon,ne] at hx hy
    grind
  · intro h
    refine ⟨«cain», ?_⟩
    rcases h with a|s
    · exact ⟨«abel», Or.inr ⟨rfl,Or.inl rfl⟩, k,
        Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩, a, by decide⟩
    · exact ⟨«seth», Or.inr ⟨rfl,Or.inl rfl⟩, k,
        Or.inr ⟨rfl,Or.inr (Or.inr rfl)⟩, s, by decide⟩

def reconstruction (interpreter reporter mother : Person) (c : Person → Prop) (d : Nat) :=
  interpreter = «rav-huna» ∧ two mother c ∧ first reporter true 2 d

theorem replacement_limit (c : Person → Prop) (k : c «cain») (a : ¬ c «abel») (d : Nat) :
    reconstruction «rav-huna» «rabbi-natan-habavli» «eve» c d ↔
    c «seth» ∧ 2 ≤ d := by
  simp [reconstruction, replacement_test c k, a, first]
  intro _
  omega

/-- Two branches, from a son and a daughter. True means the
branch supplies at least one candidate of the indicated kind. -/
structure Branches where
  sonsSon : Prop
  sonsDaughter : Prop
  daughtersSon : Prop
  daughtersDaughter : Prop

def replaces (sage : Person) (b : Branches) :=
  (b.daughtersSon ∨ b.daughtersDaughter) ∧
  ((sage = «abaye» ∧ b.sonsSon) ∨
   (sage = «rava» ∧ (b.sonsSon ∨ b.sonsDaughter)))

theorem exact_substitution_gap (b : Branches) :
    (replaces «rava» b ∧ ¬ replaces «abaye» b) ↔
    (b.daughtersSon ∨ b.daughtersDaughter) ∧ b.sonsDaughter ∧ ¬ b.sonsSon := by
  simp [replaces, «rava», «abaye»]
  grind

theorem mixed_totals_insufficient :
    replaces «rava» ⟨False,True,True,False⟩ ∧
    ¬ replaces «rava» ⟨True,True,False,False⟩ ∧
    ¬ replaces «abaye» ⟨True,True,False,False⟩ := by
  simp [replaces]

end Talmud.FamilyCounts
