import VerifiedTalmud.Catalog
/-! 125b:8–9. A true first flag selects Rabbi Ami’s report, to go and learn them; a false one Rabbi Asi’s, to go and rub them. The first flag marks the view that it was a stack of beams, on which a ship’s pole is not allowed. Rabbi Yoḥanan ben Shaul, who holds the other view, has no catalog entry. -/
namespace Talmud.BeamOrShipPole
open Catalog

def paragraph8 : List String := ["ור'", "יוחנן", "אמר", "הצריכן", "רבי", "למעשה", "מאי", "אמר", "להו", "רבי", "אמי", "אמר", "צאו", "ולמדום", "אמר", "להו", "רבי", "אסי", "אמר", "צאו", "ושפשפום", "אמר", "להו"]
def paragraph9 : List String := ["איתמר", "ר'", "יוסי", "בן", "שאול", "אמר", "סואר", "של", "קורות", "הוה", "ור'", "יוחנן", "בן", "שאול", "אמר", "גשוש", "של", "ספינה", "הוה", "מ\"ד", "גשוש", "כ\"ש", "סואר", "ומ\"ד", "סואר", "אבל", "גשוש", "קפיד", "עליה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev prepared (ammiVersion taught rubbed : Bool) := if ammiVersion then taught else rubbed
abbrev usable (beamOnlyView isPole : Bool) := !(beamOnlyView && isPole)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 3 = ["יוחנן", "אמר", "הצריכן"]) else
  if p = «rabi» then decide ((words.drop 3).take 2 = ["הצריכן", "רבי"]) else
  if p = «rabbi-ammi» then decide ((words.drop 9).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 16).take 2 = ["רבי", "אסי"]) else
  if p = «rebbi-yossi-b-shaul» then decide ((words.drop 25).take 3 = ["יוסי", "בן", "שאול"]) else
  false

theorem textualCase (t r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rebbi-yossi-b-shaul» = true ∧
     (words.drop 12).take 2 = ["צאו", "ולמדום"]) ∧
    (prepared true t r = t ∧ prepared false t r = r) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rebbi-yossi-b-shaul» = true ∧
     (words.drop 29).take 4 = ["סואר", "של", "קורות", "הוה"]) ∧
    (usable false p = true ∧ (usable true p = true ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BeamOrShipPole
