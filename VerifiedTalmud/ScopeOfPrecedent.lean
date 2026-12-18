import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ScopeOfPrecedent
open Catalog
set_option autoImplicit false

/-! Yevamot 116b:5–16. SOURCE: the suggested correspondence
between disputes and the two replies. Restrict to crossing by boat
or bridge, and compare testimony at home and from another country.
The initial geographical objection precedes Beit Hillel's retraction. -/
inductive Scope where | precedent | allRivers

def named : Scope → Option Person
  | .precedent => some «rabbi-hananya-b-akiva»
  | .allRivers => none

def forbidden (s : Scope) (jordan boat : Prop) :=
  boat ∧ (jordan ∨ s = .allRivers)

def attribution10 : List String := ["מאי", "מעשה", "שהיה", "דאמר", "רב", "יהודה", "אמר", "שמואל", "שילפי", "קציר", "חטין", "היו", "והלכו", "עשרה", "בני", "אדם", "לקצור", "חטין", "נשכו", "נחש", "לאחד", "מהן", "ומת", "ובאת", "אשתו", "והודיעה", "לבית", "דין", "ושלחו", "ומצאו", "כדבריה", "באותה", "שעה", "אמרו", "האשה", "שאמרה", "מת", "בעלי", "תנשא", "מת", "בעלי", "תתייבם"]
def attribution11 : List String := ["נימא", "רבי", "חנניא", "בן", "עקיבא", "ורבנן", "בפלוגתא", "דבית", "שמאי", "וב\"ה", "קמיפלגי", "דתניא", "לא", "ישא", "אדם", "מי", "חטאת", "ואפר", "חטאת", "ויעבירם", "בירדן", "ובספינה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution10.drop 4).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution10.drop 6).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-hananya-b-akiva» then decide ((attribution11.drop 1).take 4 = ["רבי", "חנניא", "בן", "עקיבא"]) else
  false

def attribution15 : List String := ["רבי", "חנניא", "בן", "עקיבא", "אמר", "לך", "אנא", "דאמרי", "אף", "לב\"ש", "עד", "כאן", "לא", "קאמרי", "ב\"ש", "התם", "אלא", "משום", "דאיהי", "דייקא", "ומינסבא", "מה", "לי", "מקום", "קרוב", "מה", "לי", "מקום", "רחוק", "הכא", "משום", "מעשה", "שהיה", "בירדן", "ובספינה", "דהוה", "מעשה", "גזור", "רבנן", "בשאר", "נהרות", "דלא", "הוה", "מעשה", "לא", "גזור", "רבנן"]
theorem disputed_crossings (s : Scope) (h : named s = some «rabbi-hananya-b-akiva»)
    (jordan boat : Prop) :
    (¬ (forbidden s jordan boat ↔ forbidden .allRivers jordan boat)) ↔ ¬ jordan ∧ boat := by
  cases s <;> simp [named,forbidden] at *
  grind

theorem cannot_identify (s : Scope) (jordan boat : Prop) :
    (participant «rabbi-hananya-b-akiva» = true) ∧
    ((∀ v, forbidden v jordan boat ↔ forbidden s jordan boat) ↔ (jordan ∨ ¬ boat)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have x := (h .precedent).trans (h .allRivers).symm
    simp [forbidden] at x
    grind
  · intro h v
    unfold forbidden
    grind

/-- MODELING: alternative grounds for accepting testimony at a
distance. Either regular traffic or independent care can suffice. -/
def accepted (localReport caravans careful : Prop) :=
  localReport ∨ caravans ∨ careful

def extendsToDistant (caravans careful : Prop) :=
  ∀ localReport, accepted localReport caravans careful

theorem enough_either (traffic care : Prop) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-hananya-b-akiva» = true) ∧
    (extendsToDistant traffic care ↔ traffic ∨ care) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    simpa [accepted] using h False
  · exact fun h _ => Or.inr h

theorem cannot_identify_reason (t c t' c' : Prop) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-hananya-b-akiva» = true) ∧
    ((∀ place, accepted place t c ↔ accepted place t' c') ↔
    ((t ∨ c) ↔ (t' ∨ c'))) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    simpa [accepted] using h False
  · intro h place
    unfold accepted
    rw [h]

/-- Both directions of the proposed analogy have counterexamples. -/
theorem careful_but_restricted (s : Scope) (h : named s = some «rabbi-hananya-b-akiva») :
    extendsToDistant False True ∧ ¬ forbidden s False True := by
  rw [(enough_either False True).2]
  cases s <;> simp [named,forbidden] at *

theorem distant_but_general :
    ¬ extendsToDistant False False ∧ forbidden .allRivers False True := by
  simp [(enough_either _ _).2,forbidden]

theorem independent (testimony decree : Prop) :
    (named .precedent = some «rabbi-hananya-b-akiva» ∧
     attribution15.take 4 = ["רבי","חנניא","בן","עקיבא"]) ∧
    (∃ (care : Prop) (s : Scope), (extendsToDistant False care ↔ testimony) ∧
      (forbidden s False True ↔ decree)) := by
  refine ⟨by decide, ?_⟩
  by_cases h : decree
  · exact ⟨testimony,.allRivers,by simp [(enough_either _ _).2,forbidden,h]⟩
  · exact ⟨testimony,.precedent,by simp [(enough_either _ _).2,forbidden,h]⟩

end Talmud.ScopeOfPrecedent
