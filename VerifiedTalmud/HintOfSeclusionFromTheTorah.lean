import VerifiedTalmud.Catalog
/-! 80b:6–8. The flags mark that it is a son with his mother and that the woman is a forbidden relation. A son may be alone with his mother; seclusion with any other forbidden relation is prohibited. The flags mark a maternal brother and one who hates him. The verse warns even about a maternal brother who does not hate him, not only a paternal brother who does. -/
namespace Talmud.HintOfSeclusionFromTheTorah
open Catalog

def paragraph6 : List String := ["מנא", "הני", "מילי", "א\"ר", "יוחנן", "משום", "ר'", "ישמעאל", "רמז", "ליחוד", "מן", "התורה", "מנין", "שנאמר", "(דברים", "יג,", "ז)", "כי", "יסיתך", "אחיך", "בן", "אמך"]
def paragraph7 : List String := ["וכי", "בן", "אם", "מסית", "בן", "אב", "אינו", "מסית", "אלא", "לומר", "לך", "בן", "מתייחד", "עם", "אמו", "ואסור", "להתייחד", "עם", "כל", "עריות", "שבתורה"]
def paragraph8 : List String := ["פשטיה", "דקרא", "במאי", "כתיב", "אמר", "אביי", "לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "בן", "אב", "דסני", "ליה", "ועייץ", "ליה", "עצות", "רעות", "אלא", "אפילו", "בן", "אם", "דלא", "סני", "ליה", "אימא", "צייתי", "ליה", "קמ\"ל"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev permittedSeclusion (motherSon isErvah : Bool) : Bool := motherSon || !isErvah
abbrev warned (maternalBrother hates : Bool) : Bool := maternalBrother || hates

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 2 = ["ר'", "ישמעאל"]) else
  if p = «abaye» then decide ((words.drop 47).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (m e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 33).take 4 = ["בן", "מתייחד", "עם", "אמו"]) ∧
    (permittedSeclusion m e = false ↔ m = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 62).take 7 = ["אלא", "אפילו", "בן", "אם", "דלא", "סני", "ליה"]) ∧
    (warned true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HintOfSeclusionFromTheTorah
