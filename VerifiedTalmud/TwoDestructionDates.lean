import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 29a:8-9. The accounts naming Nebuzaradan cite the seventh and tenth, reconciled by distinguishing entry from later events.
MODEL: Model the intervening calendar dates only. Do not assign a further event to a day based solely on the gap.
-/
namespace Talmud.TwoDestructionDates
open Catalog

def test (v : Person) (d : Nat) := v=«nebuzaradan» ∧ (7<d ∧ d<10)

def attribution8 : List String := ["חרב", "הבית", "בראשונה", "דכתיב", "(מלכים", "ב", "כה,", "ח)", "ובחדש", "החמישי", "בשבעה", "לחדש", "היא", "שנת", "תשע", "עשרה", "[שנה]", "למלך", "נבוכדנצר", "מלך", "בבל", "בא", "נבוזראדן", "רב", "טבחים", "עבד", "מלך", "בבל", "ירושלם", "וישרוף", "את", "בית", "ה'", "וגו'", "וכתיב", "(ירמיהו", "נב,", "יב)", "ובחדש", "החמישי", "בעשור", "לחדש", "היא", "שנת", "תשע", "עשרה", "[שנה]", "למלך", "נבוכדנצר", "מלך", "בבל", "בא", "נבוזראדן", "רב", "טבחים", "עמד", "לפני", "מלך", "בבל", "בירושלם", "וגו'"]

def participant (p : Person) : Bool :=
  if p = «nebuchadnezzar» then decide ((attribution8.drop 18).take 8 = ["נבוכדנצר", "מלך", "בבל", "בא", "נבוזראדן", "רב", "טבחים", "עבד"]) else
  if p = «jeremiah» then decide ((attribution8.drop 35).take 3 = ["(ירמיהו", "נב,", "יב)"]) else
  false

theorem criterion (d : Nat) :
    (participant «nebuchadnezzar» = true ∧
     participant «jeremiah» = true) ∧
    (test «nebuzaradan» d ∧ ¬test «nebuzaradan» (d+1) ↔ d=9) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (d e : Nat) (q : test «nebuzaradan» d) (h : test «nebuzaradan» e) (k : d<e) :
    (participant «nebuchadnezzar» = true ∧
     participant «jeremiah» = true) ∧
    (d=8 ∧ e=9) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.TwoDestructionDates
