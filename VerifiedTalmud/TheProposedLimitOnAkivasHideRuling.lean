import VerifiedTalmud.Catalog
/-! 122a:8. The proposed restriction and the broader ruling both recognize nullification of attached flesh in the first case. True as input denotes separation by an animal. Denial of nullification in the animal case belongs to the suggested restriction. It is precisely where the readings diverge. -/
namespace Talmud.TheProposedLimitOnAkivasHideRuling
open Catalog

def words : List String := ["פשיטא", "מהו", "דתימא", "כי", "קאמר", "ר\"ע", "ה\"מ", "פלטתו", "סכין", "אבל", "פלטתו", "חיה", "לא", "בטיל"]

abbrev narrow115 (animal : Bool) := !animal
abbrev broad115 (_animal : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 5).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 8 = ["מהו", "דתימא", "כי", "קאמר", "ר\"ע", "ה\"מ", "פלטתו", "סכין"]) ∧
    (narrow115 false = true ∧ broad115 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 5 = ["אבל", "פלטתו", "חיה", "לא", "בטיל"]) ∧
    (narrow115 a ≠ broad115 a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheProposedLimitOnAkivasHideRuling
