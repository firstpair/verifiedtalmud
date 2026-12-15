import VerifiedTalmud.Catalog
/-! 125b:14. Compare the words after the Sages’ introduction with those after the interrogative. Keep Rav Kahana’s name as written without selecting a numbered namesake. The answer itself continues beyond the citation. -/
namespace Talmud.BothCasesInTheShutterInquiry
open Catalog

def words : List String := ["וחכ\"א", "בין", "כך", "ובין", "כך", "פוקקין", "בו:", "מאי", "בין", "כך", "ובין", "כך", "אמר", "ר'", "אבא", "אמר", "רב", "כהנא"]

abbrev casesNamed := (words.drop 1).take 4
abbrev inquiry := (words.drop 8).take 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 13).take 2 = ["ר'", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 1).take 6 = ["בין", "כך", "ובין", "כך", "פוקקין", "בו:"] ∧
     (words.drop 7).take 5 = ["מאי", "בין", "כך", "ובין", "כך"]) ∧
    (casesNamed = ["בין","כך","ובין","כך"] ∧ inquiry = casesNamed) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 14).take 4 = ["אבא", "אמר", "רב", "כהנא"]) ∧
    (words.drop 14 = ["אבא","אמר","רב","כהנא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothCasesInTheShutterInquiry
