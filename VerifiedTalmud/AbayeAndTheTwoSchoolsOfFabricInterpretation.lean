import VerifiedTalmud.Catalog
/-! 39b:14–15. Locate the six additional material descriptions in order. The list precedes the concluding appeal to the extra expression in the verse. Compare the closing pair with the initial designation. In the second paragraph the singular noun occurs three times after removing punctuation, ending with the inclusive particle followed by that noun. -/
namespace Talmud.AbayeAndTheTwoSchoolsOfFabricInterpretation
open Catalog

def paragraph14 : List String := ["דתנא", "דבי", "רבי", "ישמעאל", "הואיל", "ונאמרו", "בגדים", "בתורה", "סתם", "ופרט", "לך", "הכתוב", "באחד", "מהן", "צמר", "ופשתים", "אף", "כל", "צמר", "ופשתים"]
def paragraph15 : List String := ["אמר", "אביי", "והאי", "תנא", "דבי", "רבי", "ישמעאל", "מפקא", "מאידך", "תנא", "דבי", "רבי", "ישמעאל", "דתנא", "דבי", "ר'", "ישמעאל", "בגד", "אין", "לי", "אלא", "בגד", "צמר", "מנין", "לרבות", "צמר", "גמלים", "וצמר", "ארנבים", "ונוצה", "של", "עזים", "והכלך", "והסריקין", "והשיראין", "מנין", "ת\"ל", "או", "בגד:"]

def words : List String := paragraph14 ++ paragraph15
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def extra : List Nat := [45, 47, 49, 52, 53, 54]
def finalWords := ((words.drop (words.length-2)).map letters)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 21).take 1 = ["אביי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 2 = ["צמר", "ופשתים"] ∧
     (words.drop 45).take 4 = ["צמר", "גמלים", "וצמר", "ארנבים"] ∧
     (words.drop 52).take 3 = ["והכלך", "והסריקין", "והשיראין"]) ∧
    (extra.length = 6 ∧ extra.Pairwise (· < ·) ∧ extra.getLast?.getD 0 < words.length - 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 37).take 6 = ["בגד", "אין", "לי", "אלא", "בגד", "צמר"] ∧
     (words.drop 43).take 2 = ["מנין", "לרבות"] ∧
     (words.drop 57).take 2 = ["או", "בגד:"]) ∧
    (finalWords = ["או".toList,"בגד".toList] ∧ (paragraph15.map letters).count "בגד".toList = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeAndTheTwoSchoolsOfFabricInterpretation
