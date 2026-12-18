import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.JourneyCounting
open Catalog

/- SOURCE: Sanhedrin 94b:18–19.
MODELING: Huna’s ten journeys meet the objection of excess names. Treat prophetic addresses as excluded candidates. No exhaustive identification of the list is assumed. -/

def reconciled (p : Person) (candidates : Nat) (addresses : Nat) := p=«rav-huna» ∧ candidates=10+addresses

def attribution19 : List String := ["הני", "טובא", "הויין", "צהלי", "קולך", "בת", "גלים", "נביא", "הוא", "דקאמר", "לה", "לכנסת", "ישראל", "צהלי", "קולך", "בת", "גלים", "בתו", "של", "אברהם", "יצחק", "ויעקב", "שעשו", "מצות", "כגלי", "הים", "הקשיבה", "לישה", "מהאי", "לא", "תסתפי", "אלא", "איסתפי", "מנבוכדנצר", "הרשע", "דמתיל", "כאריה", "שנא'", "(ירמיהו", "ד,", "ז)", "עלה", "אריה", "מסובכו", "וגו'"]

def participant (p : Person) : Bool :=
  if p = «abraham» then decide ((attribution19.drop 19).take 1 = ["אברהם"]) else
  if p = «isaac» then decide ((attribution19.drop 20).take 1 = ["יצחק"]) else
  if p = «jacob» then decide ((attribution19.drop 21).take 1 = ["ויעקב"]) else
  if p = «nebuchadnezzar» then decide ((attribution19.drop 33).take 1 = ["מנבוכדנצר"]) else
  if p = «jeremiah» then decide ((attribution19.drop 38).take 1 = ["(ירמיהו"]) else
  false

theorem excessCriterion (candidates : Nat) (addresses : Nat) : (participant «abraham» = true ∧
     participant «isaac» = true ∧
     participant «jacob» = true ∧
     participant «nebuchadnezzar» = true ∧
     participant «jeremiah» = true) ∧
    (reconciled «rav-huna» candidates addresses → (10<candidates ↔ addresses>0)) := by
  refine ⟨by decide, ?_⟩
  unfold reconciled at *
  grind

theorem twoReinterpretations (candidates : Nat) (addresses : Nat) : (participant «abraham» = true ∧
     participant «isaac» = true ∧
     participant «jacob» = true ∧
     participant «nebuchadnezzar» = true ∧
     participant «jeremiah» = true) ∧
    (reconciled «rav-huna» candidates addresses → (addresses=2 ↔ candidates=12)) := by
  refine ⟨by decide, ?_⟩
  unfold reconciled at *
  grind

end Talmud.JourneyCounting
