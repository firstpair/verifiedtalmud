import VerifiedTalmud.Catalog
/-! 93a:11–12. With three hundred in the estate, after the first hundred she has a claim on only one hundred fifty of what remains; half of that is seventy-five. Shmuel: the woman owed three hundred wrote to the others that she has no dealings with them over the first hundred. The mishna’s shares are 50, 100 and 150, which use the whole estate. -/
namespace Talmud.NoDealingsWithYouOverTheFirstHundred
open Catalog

def paragraph11 : List String := ["של", "מאתים", "מנה", "שבעים", "וחמשה", "הוא", "דאית", "לה"]
def paragraph12 : List String := ["אמר", "שמואל", "בכותבת", "בעלת", "שלש", "מאות", "לבעלת", "מאתים", "ולבעלת", "מנה", "דין", "ודברים", "אין", "לי", "עמכם", "במנה"]

def words : List String := paragraph11 ++ paragraph12
abbrev claim200 : Nat := 300 - 100 - 50
abbrev share : Nat := claim200 / 2

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 8 = ["של", "מאתים", "מנה", "שבעים", "וחמשה", "הוא", "דאית", "לה"]) ∧
    (claim200 = 150 ∧ share = 75) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 6 = ["דין", "ודברים", "אין", "לי", "עמכם", "במנה"]) ∧
    (50 + 100 + 150 = 300) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoDealingsWithYouOverTheFirstHundred
