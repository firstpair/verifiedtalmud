import VerifiedTalmud.Catalog
/-! 39b:1–2. The Rabbis answer the late-witness argument from 39a. A precaution against future disrespect can produce observance even when the day lacks Torah festival status. The first paragraph closes the answer. The second opens with an additive and names Rabbi Yehuda, introducing the next discussion without attributing the preceding explanation to him. -/
namespace Talmud.TheFirstDayAndTheAdditionalRuling
open Catalog

def paragraph1 : List String := ["ורבנן", "התם", "כי", "היכי", "דלא", "לזלזולי", "ביה:"]
def paragraph2 : List String := ["ועוד", "א\"ר", "יהודה", "וכו':"]

def words : List String := paragraph1 ++ paragraph2
abbrev observed166 (torah precaution : Bool) := torah || precaution

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 1 = ["יהודה"]) else
  false

theorem textualCase (t p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["ורבנן", "התם", "כי", "היכי", "דלא", "לזלזולי", "ביה:"]) ∧
    ((observed166 t p = true ∧ t = false) ↔ t = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["ועוד", "א\"ר", "יהודה", "וכו':"]) ∧
    (paragraph1.head? = some "ורבנן" ∧ paragraph2.take 3 = ["ועוד","א\"ר","יהודה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFirstDayAndTheAdditionalRuling
