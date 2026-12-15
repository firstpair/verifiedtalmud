import VerifiedTalmud.Catalog
/-! 79b:9–11. Number the two sentences in their textual order. Rabbi Shimon chooses the first and the Sages the second. Both choose the less severe on their own ordering. The Gemara returns to a different mixture. Assume innocent people cannot be subjected to the collective sanction. The following mnemonic supplies no answer by itself. -/
namespace Talmud.WhoAreTheOthersInTheMixture
open Catalog

def paragraph9 : List String := ["הנהרגין", "בנחנקין", "ר\"ש", "אומר", "בסייף", "וחכ\"א", "בחנק:"]
def paragraph10 : List String := ["גמ׳", "מאן", "אחרים", "אילימא", "אחרים", "כשרים", "פשיטא", "ותו", "בהא", "לימא", "רבי", "יהודה", "כונסין", "אותן", "לכיפה"]
def paragraph11 : List String := ["(סימן", "בשר\"ק)"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
inductive Outcome where | first | second deriving DecidableEq
abbrev lesser (firstHarsher : Bool) : Outcome := if firstHarsher then .second else .first
abbrev compatible (innocent collective : Bool) := innocent = true → collective = false

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["ר\"ש", "אומר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["הנהרגין", "בנחנקין", "ר\"ש", "אומר", "בסייף", "וחכ\"א", "בחנק:"]) ∧
    (lesser h ≠ lesser (!h)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 6 = ["מאן", "אחרים", "אילימא", "אחרים", "כשרים", "פשיטא"] ∧
     (words.drop 15).take 7 = ["בהא", "לימא", "רבי", "יהודה", "כונסין", "אותן", "לכיפה"]) ∧
    (compatible i true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WhoAreTheOthersInTheMixture
