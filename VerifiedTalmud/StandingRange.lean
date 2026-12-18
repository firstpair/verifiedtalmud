import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-! Kiddushin 33a:13–14 and 33b:15–16. MODEL: approach and departure
are separate. A person in view is assumed to have been noticed unless
the very question concerns recognition. Count the four-cubit mark as
within range and the end of the fourth cubit as the release point. -/
namespace Talmud.StandingRange
open Catalog

inductive Office where | scholar | chiefJudge | nasi
  deriving DecidableEq
open Office

def start (authority : Person) (o : Office) (seen : Prop) (distance : Nat) :=
  authority = «rebbi-eudaimon-from-haifa» ∧ seen ∧ (o ≠ scholar ∨ distance ≤ 4)

def finish (authority : Person) (o : Office) (passed : Nat) (seated : Prop) :=
  authority = «rebbi-eudaimon-from-haifa» ∧
    ((o = nasi ∧ seated) ∨ (o ≠ nasi ∧ 4 ≤ passed))

def abayeRule (p : Person) (primary seen : Prop) (d : Nat) :=
  p = «abaye» ∧ seen ∧ (primary ∨ d ≤ 4)

def attribution15 : List String := ["(שמות", "לג,", "ח)", "והביטו", "אחרי", "משה", "עד", "בואו", "האהלה", "ר'", "אמי", "ור'", "יצחק", "נפחא", "חד", "אמר", "לגנאי", "וחד", "אמר", "לשבח", "מאן", "דאמר", "לגנאי", "כדאיתא", "מ\"ד", "לשבח", "אמר", "חזקיה"]
def attribution16 : List String := ["אמר", "לי", "ר'", "חנינא", "בריה", "דר'", "אבהו", "א\"ר", "אבהו", "א\"ר", "אבדימי", "דמן", "חיפא", "חכם", "עובר", "עומד", "מלפניו", "ד'", "אמות", "וכיון", "שעבר", "ד'", "אמות", "יושב", "אב", "ב\"ד", "עובר", "עומד", "מלפניו", "מלא", "עיניו", "וכיון", "שעבר", "ד'", "אמות", "יושב", "נשיא", "עובר", "עומד", "מלפניו", "מלא", "עיניו", "ואינו", "יושב", "עד", "שישב", "במקומו", "שנאמר", "והביטו", "אחרי", "משה", "עד", "בואו", "האהלה"]

def participant (p : Person) : Bool :=
  if p = «moses» then decide ((attribution15.drop 5).take 1 = ["משה"]) else
  if p = «hizkiyah-b-hiyya» then decide ((attribution15.drop 27).take 1 = ["חזקיה"]) else
  if p = «rebbi-hananiah-b-rebbi-abbahu» then decide ((attribution16.drop 2).take 5 = ["ר'", "חנינא", "בריה", "דר'", "אבהו"]) else
  if p = «rabbi-abahu» then decide ((attribution16.drop 7).take 2 = ["א\"ר", "אבהו"]) else
  false

theorem distance_changes (seen : Prop) (d : Nat) :
    (abayeRule «abaye» True seen d ∧ ¬ abayeRule «abaye» False seen d) ↔ seen ∧ 4 < d := by
  simp [abayeRule]
  <;> grind

theorem unseen (p : Prop) (d : Nat) : ¬ abayeRule «abaye» p False d := by
  simp [abayeRule]

theorem teacher_pair (seen : Prop) (d : Nat) :
    (abayeRule «abaye» False seen d ↔ start «rebbi-eudaimon-from-haifa» scholar seen d) ∧
    (abayeRule «abaye» True seen d ↔ start «rebbi-eudaimon-from-haifa» chiefJudge seen d) := by
  simp [abayeRule,start]

theorem same_start (o : Office) :
    (participant «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     participant «rabbi-abahu» = true) ∧
    ((∀ s d, start «rebbi-eudaimon-from-haifa» o s d ↔
      start «rebbi-eudaimon-from-haifa» nasi s d) ↔ o = chiefJudge ∨ o = nasi) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have e := h True 5
    cases o <;> simp [start] at *
  · rintro (rfl|rfl) <;> simp [start]

theorem same_finish (o : Office) :
    (participant «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     participant «rabbi-abahu» = true) ∧
    ((∀ d s, finish «rebbi-eudaimon-from-haifa» o d s ↔
      finish «rebbi-eudaimon-from-haifa» scholar d s) ↔ o = scholar ∨ o = chiefJudge) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have e := h 5 False
    cases o <;> simp [finish] at *
  · rintro (rfl|rfl) <;> simp [finish]

theorem intermediate (o : Office) :
    (participant «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     participant «rabbi-abahu» = true) ∧
    (((∀ s d, start «rebbi-eudaimon-from-haifa» o s d ↔
      start «rebbi-eudaimon-from-haifa» nasi s d) ∧
     (∀ d s, finish «rebbi-eudaimon-from-haifa» o d s ↔
      finish «rebbi-eudaimon-from-haifa» scholar d s)) ↔ o = chiefJudge) := by
  refine ⟨by decide, ?_⟩
  rw [(same_start o).2,(same_finish o).2]
  cases o <;> simp

theorem after_passing (d : Nat) (s : Prop) :
    (participant «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     participant «rabbi-abahu» = true) ∧
    ((finish «rebbi-eudaimon-from-haifa» chiefJudge d s ∧
     ¬ finish «rebbi-eudaimon-from-haifa» nasi d s) ↔ 4 ≤ d ∧ ¬ s) := by
  refine ⟨by decide, ?_⟩
  simp [finish]

theorem no_distance_only :
    (participant «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     participant «rabbi-abahu» = true) ∧
    (¬ ∃ f : Nat → Prop, ∀ d s, f d ↔ finish «rebbi-eudaimon-from-haifa» nasi d s) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  have e := (h 5 False).mp ((h 5 True).mpr (by simp [finish]))
  simp [finish] at e

-- The verse about Moses illustrates just one of the two anonymous
-- assignments of praise and criticism preserved in the exchange.
def pair (p q : Person) :=
  (p = «rabbi-ammi» ∧ q = «rabbi-yitzhak-nappaha») ∨
  (p = «rabbi-yitzhak-nappaha» ∧ q = «rabbi-ammi»)

theorem unresolved (p : Person) :
    (participant «moses» = true ∧
     participant «hizkiyah-b-hiyya» = true) ∧
    (((∃ critic, pair p critic) ∧ (∃ praiser, pair praiser p)) ↔
    p = «rabbi-ammi» ∨ p = «rabbi-yitzhak-nappaha») := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨⟨_,h⟩,_⟩
    exact h.imp And.left And.left
  · rintro (rfl|rfl)
    · exact ⟨⟨_,.inl ⟨rfl,rfl⟩⟩,_,.inr ⟨rfl,rfl⟩⟩
    · exact ⟨⟨_,.inr ⟨rfl,rfl⟩⟩,_,.inl ⟨rfl,rfl⟩⟩

end Talmud.StandingRange
