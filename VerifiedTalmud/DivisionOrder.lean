import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 6:8:8. Jonah reconciles Samuel and Eleazar with two scenarios.
MODEL: distinguish seller separation from order of receipt per notes
199–204. Silence about the other cases is not a contrary ruling.
-/
namespace Talmud.DivisionOrder
open Catalog

def attested (teacher : Person) (separated last : Prop) :=
  teacher = «rabbi-yonah» ∧ ((separated ∧ ¬last) ∨ (¬separated ∧ last))

def consistent (view : Person) (p : Prop → Prop → Prop) :=
  ∀ a b, attested view a b → p a b

def attribution8 : List String := ["שְׁמוּאֵל", "אָמַר", "בִּמְחַלֵּיק", "בְּיָדָיו.", "אָמַר", "רִבִּי", "לָעְזָר", "וְהוּא", "שֶׁנָּטַל", "חֶלְקוֹ", "בְסוֹף.", "אָמַר", "רִבִּי", "יוֹנָה", "צוּרְכָה", "לְדֵן", "וְצוּרְכָה", "לְדֵן.", "חִילֵּק", "בְּיָדוֹ", "וְנָטַל", "חֶלְקוֹ", "בַתְּחִילָּה", "אֵינוֹ", "צָרִיךְ", "לְעַשֵּׂר", "אֶלָּא", "עַל", "שֶׁלּוֹ.", "לֹא", "חִילֵּק", "בְּיָדיוֹ", "וְנָטַל", "חֶלְקוֹ", "בַסּוֹף", "אֵינוֹ", "מְעַשֵּׂר", "אֶלָּא", "עַל", "שֶׁלּוֹ."]

def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((attribution8.drop 0).take 2 = ["שְׁמוּאֵל", "אָמַר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution8.drop 5).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem forcedCases (a b : Prop) :
    (participant «shmuel-(amora)» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    ((∀ p, consistent «rabbi-yonah» p → p a b) ↔ ¬(a ↔ b)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have e := h (attested «rabbi-yonah») (fun _ _ x => x)
    unfold attested at e
    grind
  · intro h p c
    exact c a b ⟨rfl,by grind⟩

theorem remaining (a b : Prop) :
    (participant «shmuel-(amora)» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    ((∃ p, consistent «rabbi-yonah» p ∧ ¬p a b) ↔ (a ↔ b)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨p,c,n⟩
    by_cases e : a ↔ b
    · exact e
    · exact (n ((forcedCases _ _).2.mpr e p c)).elim
  · intro h
    exact ⟨attested «rabbi-yonah»,fun _ _ x => x,fun e => by unfold attested at e; grind⟩

theorem twoExtensions :
    (participant «shmuel-(amora)» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (∃ p q, consistent «rabbi-yonah» p ∧ consistent «rabbi-yonah» q ∧
      p True True ∧ ¬q True True ∧ ¬p False False ∧ q False False) := by
  refine ⟨by decide, ?_⟩
  refine ⟨fun a b => a ∨ b, fun a b => ¬a ∨ ¬b, ?_⟩
  unfold consistent attested
  grind

end Talmud.DivisionOrder
