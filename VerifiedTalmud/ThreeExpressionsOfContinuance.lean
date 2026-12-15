import VerifiedTalmud.Catalog
/-! 54a:14–15. Preserve the order in the school tradition. The passage does not identify a numbered Eliezer ben Yaakov. Compare the final pair with the two subsequent headings, retaining the conjunctive spelling. -/
namespace Talmud.ThreeExpressionsOfContinuance
open Catalog

def paragraph14 : List String := ["תנא", "דבי", "ר\"א", "בן", "יעקב", "כל", "מקום", "שנאמר", "נצח", "סלה", "ועד", "אין", "לו", "הפסק", "עולמית", "נצח", "דכתיב", "(ישעיהו", "נז,", "טז)", "כי", "לא", "לעולם", "אריב", "ולא", "לנצח", "אקצוף"]
def paragraph15 : List String := ["סלה", "דכתיב", "(תהלים", "מח,", "ט)", "כאשר", "שמענו", "כן", "ראינו", "בעיר", "ה'", "צבאות", "בעיר", "אלהינו", "אלהים", "יכוננה", "עד", "עולם", "סלה", "ועד", "דכתיב", "(שמות", "טו,", "יח)", "ה'", "ימלוך", "לעולם", "ועד:"]

def words : List String := paragraph14 ++ paragraph15
abbrev terms := (paragraph14.drop 8).take 3
abbrev firstCitation := «isaiah»

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 17).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     (words.drop 5).take 10 = ["כל", "מקום", "שנאמר", "נצח", "סלה", "ועד", "אין", "לו", "הפסק", "עולמית"] ∧
     (words.drop 15).take 5 = ["נצח", "דכתיב", "(ישעיהו", "נז,", "טז)"]) ∧
    (terms = ["נצח","סלה","ועד"] ∧ firstCitation = «isaiah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     (words.drop 27).take 2 = ["סלה", "דכתיב"] ∧
     (words.drop 43).take 5 = ["עד", "עולם", "סלה", "ועד", "דכתיב"] ∧
     (words.drop 53).take 2 = ["לעולם", "ועד:"]) ∧
    (terms.drop 1 = ["סלה","ועד"] ∧ terms.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeExpressionsOfContinuance
