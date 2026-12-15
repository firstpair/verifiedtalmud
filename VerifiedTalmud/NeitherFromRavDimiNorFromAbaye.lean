import VerifiedTalmud.Catalog
/-! 26a:1–2. The flag marks Rav Dimi’s verse (“from their transgressions”) as against Abaye’s (“for all their transgressions”). The ruling is resolved from neither of them. The flags mark that only the Omnipresent knows of the sin and that the sinner knows of it. Yom Kippur atones for a sin known only to the Omnipresent, but not for one the sinner knows. -/
namespace Talmud.NeitherFromRavDimiNorFromAbaye
open Catalog

def paragraph1 : List String := ["למפשטיה", "לא", "מדרב", "דימי", "ולא", "מדאביי"]
def paragraph2 : List String := ["אלא", "מהא", "חטא", "שאין", "מכיר", "בו", "אלא", "המקום", "יוה\"כ", "מכפר", "ומינה", "חטא", "שאין", "מכיר", "בו", "אלא", "המקום", "הוא", "דיוה\"כ", "מכפר", "אבל", "דידע", "בה", "לא", "מכפר"]

def words : List String := paragraph1 ++ paragraph2
abbrev derivedBy (fromTheirTransgressions : Bool) : Person := if fromTheirTransgressions then «rav-dimi» else «abaye»
abbrev yomKippurAtones (onlyGodKnows sinnerKnows : Bool) : Bool := onlyGodKnows && !sinnerKnows

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 2).take 2 = ["מדרב", "דימי"]) else
  if p = «abaye» then decide ((words.drop 5).take 1 = ["מדאביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["למפשטיה", "לא", "מדרב", "דימי", "ולא", "מדאביי"]) ∧
    (derivedBy true = «rav-dimi» ∧ derivedBy false = «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g s : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 8 = ["חטא", "שאין", "מכיר", "בו", "אלא", "המקום", "יוה\"כ", "מכפר"]) ∧
    (yomKippurAtones g s = true ↔ g = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

end Talmud.NeitherFromRavDimiNorFromAbaye
