import VerifiedTalmud.Catalog
/-! 68a:11–12. Two Egyptian converts would both be hated, and an Egyptian and a Jew are not two women of one nation, as the verse requires. The first flag is one nation; the second that both are hated. Perforce he leaves the verse in a strained reading and applies it as he can, since cases where both wives are hated do not fit. -/
namespace Talmud.TwoWivesOfOneNation
open Catalog

def paragraph11 : List String := ["הני", "חייבי", "עשה", "במאי", "נינהו", "אי", "שתיהן", "מצריות", "שתיהן", "שנואות", "אי", "אחת", "מצרית", "ואחת", "ישראלית", "שתי", "נשים", "מעם", "אחד", "בעינן", "אי", "בעולה", "לכהן", "גדול", "מי", "כתיב", "תהיין", "לכהן"]
def paragraph12 : List String := ["ורבי", "עקיבא", "בעל", "כורחיך", "שבקיה", "לקרא", "דהוי", "דחיק", "ומוקי", "אנפשיה"]

def words : List String := paragraph11 ++ paragraph12
abbrev fits (sameNation bothHated : Bool) : Bool := sameNation && !bothHated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 28).take 2 = ["ורבי", "עקיבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 5 = ["שתי", "נשים", "מעם", "אחד", "בעינן"]) ∧
    (fits false h = false ∧ fits true false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 30).take 6 = ["בעל", "כורחיך", "שבקיה", "לקרא", "דהוי", "דחיק"]) ∧
    (fits s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoWivesOfOneNation
