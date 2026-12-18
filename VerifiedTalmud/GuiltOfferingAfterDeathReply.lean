import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5b:8. The flags record that the offering is brought after its owner’s death and that it is valid when offered for another purpose. If a guilt offering also comes after death, the first flag is true. -/
namespace Talmud.GuiltOfferingAfterDeathReply
open Catalog

def words : List String := ["יתיב", "רב", "הונא", "ורב", "נחמן", "ויתיב", "רב", "ששת", "גבייהו", "ויתבי", "וקאמרי", "קשיא", "ליה", "לריש", "לקיש", "אשם", "דלא", "אתי", "לאחר", "מיתה", "לימא", "ליה", "ר\"א", "אשם", "נמי", "אתי", "לאחר", "מיתה"]

abbrev difficulty (comesAfterDeath validForAnother : Bool) := !comesAfterDeath && validForAnother

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["ורב", "נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 6).take 2 = ["רב", "ששת"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 13).take 2 = ["לריש", "לקיש"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 22).take 2 = ["ר\"א", "אשם"]) else
  false

theorem textualCase (c v : Bool) :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 5 = ["אשם", "דלא", "אתי", "לאחר", "מיתה"]) ∧
    (difficulty c v = true ↔ c = false ∧ v = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases v <;> decide

theorem consequence (v : Bool) :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 5 = ["אשם", "נמי", "אתי", "לאחר", "מיתה"]) ∧
    (difficulty true v = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.GuiltOfferingAfterDeathReply
