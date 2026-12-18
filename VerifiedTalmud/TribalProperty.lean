import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TribalProperty
open Catalog
set_option autoImplicit false

def intervention (p : Person) (i c : Prop) := p=«rav-pappa» ∧ (¬i ∨ c)

def attribution17 : List String := ["אמרו", "לו", "והלא", "ממון", "עשרת", "השבטים", "מעורב", "בו", "אמר", "להם", "(ישעיהו", "לג,", "ד)", "כמשק", "גבים", "שוקק", "בו", "מה", "גבים", "הללו", "מעלין", "את", "האדם", "מטומאה", "לטהרה", "אף", "ממונם", "של", "ישראל", "כיון", "שנפל", "ביד", "עובדי", "כוכבים", "מיד", "טיהר", "(כדרב", "פפא", "דאמר", "רב", "פפא)", "עמון", "ומואב", "טהרו", "בסיחון"]

def participant (p : Person) : Bool :=
  if p = «sichon1» then decide ((attribution17.drop 44).take 1 = ["בסיחון"]) else
  if p = «isaiah» then decide ((attribution17.drop 10).take 1 = ["(ישעיהו"]) else
  false

theorem mix (i c : Prop) : (participant «sichon1» = true ∧
     participant «isaiah» = true) ∧
    ((¬intervention «rav-pappa» i c ∧ intervention «rav-pappa» i True) ↔ i ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  unfold intervention at *
  grind

theorem pool (i j c : Prop) : (participant «sichon1» = true ∧
     participant «isaiah» = true) ∧
    (intervention «rav-pappa» (i ∨ j) c ↔ intervention «rav-pappa» i c ∧ intervention «rav-pappa» j c) := by
  refine ⟨by decide, ?_⟩
  unfold intervention at *
  grind

end Talmud.TribalProperty
