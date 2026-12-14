import VerifiedTalmud.Catalog
/-! 29a:18–20. The first flag marks a woman known to be pregnant, the second that the birth itself was seen; most women bear viable offspring, so the majority decides. The mishna speaks of a woman not presumed pregnant; with neither flag there is no majority to follow. -/
namespace Talmud.MajorityWhenPregnancyKnown
open Catalog

def paragraph18 : List String := ["גמ׳", "א\"ר", "יהושע", "בן", "לוי", "עברה", "נהר", "והפילה", "מביאה", "קרבן", "ונאכל", "הלך", "אחר", "רוב", "נשים", "ורוב", "נשים", "ולד", "מעליא", "ילדן"]
def paragraph19 : List String := ["תנן", "אין", "ידוע", "אם", "ולד", "היה", "תשב", "לזכר", "ולנקבה", "ולנדה", "אמאי", "תשב", "לנדה", "לימא", "הלך", "אחר", "רוב", "נשים", "ורוב", "נשים", "ולד", "מעליא", "ילדן"]
def paragraph20 : List String := ["מתני'", "בשלא", "הוחזקה", "עוברה", "וכי", "קאמר", "ריב\"ל", "כשהוחזקה", "עוברה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev followMajority (presumedPregnant knownBirth : Bool) : Bool := presumedPregnant || knownBirth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 2).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 11).take 9 = ["הלך", "אחר", "רוב", "נשים", "ורוב", "נשים", "ולד", "מעליא", "ילדן"]) ∧
    (followMajority true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 44).take 5 = ["בשלא", "הוחזקה", "עוברה", "וכי", "קאמר"]) ∧
    (followMajority false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MajorityWhenPregnancyKnown
