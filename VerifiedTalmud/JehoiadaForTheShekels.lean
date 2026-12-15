import VerifiedTalmud.Catalog
/-! 29b:16–17. The first flag marks the view that the Shekalim reading is “When you take”, the second Rabbi Tavi’s reasoning about offerings. On the first view Jehoiada fits directly, since he collected “the money of persons by valuation”. Only through Rabbi Tavi’s reasoning (left unnamed: the catalog has only his Jerusalem entry). -/
namespace Talmud.JehoiadaForTheShekels
open Catalog

def paragraph16 : List String := ["מיתיבי", "ר\"ח", "אדר", "שחל", "להיות", "בשבת", "קורין", "בפרשת", "שקלים", "ומפטירין", "ביהוידע", "הכהן", "בשלמא", "למ\"ד", "כי", "תשא", "היינו", "דמפטירין", "ביהוידע", "הכהן", "דדמי", "ליה", "דכתיב", "(מלכים", "ב", "יב,", "ה)", "כסף", "נפשות", "ערכו"]
def paragraph17 : List String := ["אלא", "למ\"ד", "את", "קרבני", "לחמי", "מי", "דמי", "דמי", "כדר'", "טבי"]

def words : List String := paragraph16 ++ paragraph17
abbrev fits (kiTisa taviReason : Bool) : Bool := kiTisa || taviReason

def inPassage (p : Person) : Bool :=
  if p = «yehoyada» then decide ((words.drop 10).take 1 = ["ביהוידע"]) else
  false

theorem textualCase  :
    (inPassage «yehoyada» = true ∧
     (words.drop 9).take 3 = ["ומפטירין", "ביהוידע", "הכהן"]) ∧
    (fits true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «yehoyada» = true ∧
     (words.drop 30).take 7 = ["אלא", "למ\"ד", "את", "קרבני", "לחמי", "מי", "דמי"]) ∧
    (fits false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.JehoiadaForTheShekels
