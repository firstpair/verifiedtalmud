import VerifiedTalmud.Catalog
/-! 50a:7–8. The first flag says the person was martyred, the second that he had great merits besides. The report praises those whose standing comes from their martyrdom. Their standing does not come from martyrdom alone, so the report means the martyrs of Lod. ר״ע is the standard abbreviation of Rabbi Akiva. -/
namespace Talmud.MartyrsWhomNoneCanStandBeside
open Catalog

def paragraph7 : List String := ["ושמעתי", "שהיו", "אומרים", "אשרי", "מי", "שבא", "לכאן", "ותלמודו", "בידו", "ושמעתי", "שהיו", "אומרים", "הרוגי", "מלכות", "אין", "אדם", "יכול", "לעמוד", "במחיצתן"]
def paragraph8 : List String := ["(ומאן)", "נינהו", "אילימא", "ר\"ע", "וחביריו", "משום", "הרוגי", "מלכות", "ותו", "לא", "אלא", "הרוגי", "לוד"]

def words : List String := paragraph7 ++ paragraph8
abbrev meant (martyr otherMerits : Bool) : Bool := martyr && !otherMerits

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 22).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 7 = ["הרוגי", "מלכות", "אין", "אדם", "יכול", "לעמוד", "במחיצתן"]) ∧
    (meant true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 27).take 5 = ["ותו", "לא", "אלא", "הרוגי", "לוד"]) ∧
    (meant m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MartyrsWhomNoneCanStandBeside
