import VerifiedTalmud.Catalog
/-! 16b:20. The same word for their name appears after each candidate. The question rejects treating the comparison as a replacement name for Israel. The closing clause makes conduct the point of distinction. This records the interpretation of Amos in the passage. -/
namespace Talmud.ComparisonAndNamingInAmos
open Catalog

def words : List String := ["כיוצא", "בדבר", "אתה", "אומר", "(עמוס", "ט,", "ז)", "הלא", "כבני", "כושיים", "אתם", "לי", "(בית)", "ישראל", "וכי", "כושיים", "שמן", "והלא", "ישראל", "שמן", "אלא", "מה", "כושי", "משונה", "בעורו", "אף", "ישראל", "משונין", "במעשיהן", "מכל", "האומות"]

abbrev question180 := (words.drop 14).take 6
abbrev ending180 := words.drop (words.length-5)

def inPassage (p : Person) : Bool :=
  if p = «amos» then decide ((words.drop 4).take 1 = ["(עמוס"]) else
  false

theorem textualCase  :
    (inPassage «amos» = true ∧
     (words.drop 7).take 7 = ["הלא", "כבני", "כושיים", "אתם", "לי", "(בית)", "ישראל"] ∧
     (words.drop 14).take 6 = ["וכי", "כושיים", "שמן", "והלא", "ישראל", "שמן"]) ∧
    (question180 = ["וכי","כושיים","שמן","והלא","ישראל","שמן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «amos» = true ∧
     (words.drop 25).take 6 = ["אף", "ישראל", "משונין", "במעשיהן", "מכל", "האומות"]) ∧
    (ending180 = ["ישראל","משונין","במעשיהן","מכל","האומות"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ComparisonAndNamingInAmos
