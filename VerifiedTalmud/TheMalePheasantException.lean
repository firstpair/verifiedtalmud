import VerifiedTalmud.Catalog
/-! 140b:12. Restrict the comparison to males in this baraita. Rabbi Eliezer treats the male pheasant as exceptional. Keep the authority fixed while replacing an ordinary male with the named exception. -/
namespace Talmud.TheMalePheasantException
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "זכר", "דעלמא", "פטור", "קורא", "זכר", "ר\"א", "מחייב", "וחכמים", "פוטרין:"]

abbrev send106 (eliezer pheasant : Bool) := eliezer && pheasant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 1 = ["ר\"א"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 9 = ["זכר", "דעלמא", "פטור", "קורא", "זכר", "ר\"א", "מחייב", "וחכמים", "פוטרין:"]) ∧
    (send106 true p ≠ send106 false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 3 = ["זכר", "דעלמא", "פטור"] ∧
     (words.drop 6).take 4 = ["קורא", "זכר", "ר\"א", "מחייב"]) ∧
    (send106 e false ≠ send106 e true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheMalePheasantException
