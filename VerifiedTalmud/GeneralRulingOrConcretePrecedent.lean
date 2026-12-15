import VerifiedTalmud.Catalog
/-! 130b:6–7. Record endorsement of Yohanan ben Beroka first and report of an actual decision second. Follow the edition in assigning priority to general rulings for Zerika and decided cases for Abba. -/
namespace Talmud.GeneralRulingOrConcretePrecedent
open Catalog

def paragraph6 : List String := ["א\"ר", "זריקא", "א\"ר", "אמי", "א\"ר", "חנינא", "אמר", "רבי", "הלכה", "כר'", "יוחנן", "בן", "ברוקה", "אמר", "ליה", "ר'", "אבא", "הורה", "איתמר"]
def paragraph7 : List String := ["במאי", "קמיפלגי", "מר", "סבר", "הלכה", "עדיפא", "ומר", "סבר", "מעשה", "רב"]

def words : List String := paragraph6 ++ paragraph7
abbrev report (abba : Bool) := (true, abba)
abbrev preferred (abba incident : Bool) := abba == incident

def inPassage (p : Person) : Bool :=
  if p = «rabbi-zerika» then decide ((words.drop 0).take 2 = ["א\"ר", "זריקא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 2).take 2 = ["א\"ר", "אמי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 4).take 2 = ["א\"ר", "חנינא"]) else
  if p = «rabi» then decide ((words.drop 7).take 1 = ["רבי"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 9).take 4 = ["כר'", "יוחנן", "בן", "ברוקה"]) else
  if p = «rabbi-abba» then decide ((words.drop 15).take 2 = ["ר'", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 0).take 13 = ["א\"ר", "זריקא", "א\"ר", "אמי", "א\"ר", "חנינא", "אמר", "רבי", "הלכה", "כר'", "יוחנן", "בן", "ברוקה"] ∧
     (words.drop 13).take 6 = ["אמר", "ליה", "ר'", "אבא", "הורה", "איתמר"]) ∧
    ((report false).1 = (report true).1 ∧ (report false).2 ≠ (report true).2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 21).take 8 = ["מר", "סבר", "הלכה", "עדיפא", "ומר", "סבר", "מעשה", "רב"]) ∧
    (preferred true i ≠ preferred false i ∧ preferred i (report i).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.GeneralRulingOrConcretePrecedent
