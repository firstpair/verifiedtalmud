import VerifiedTalmud.Catalog
/-! 15b:11–12. There Rav speaks because people do not give gifts to a stranger; with one’s sister he might concede to Shmuel. The first flag is that the case is with a stranger; the second that it is with one’s sister. Had it been stated only for the sister, Shmuel might concede to Rav in the other case, so both are needed. The first flag is that it was stated for the stranger; the second that it was stated for the sister. -/
namespace Talmud.RavAndShmuelOnTheSisterAndTheRobber
open Catalog

def paragraph11 : List String := ["צריכא", "דאי", "איתמר", "בהא", "בהא", "קאמר", "רב", "דלא", "עבדי", "אינשי", "דיהבי", "מתנות", "לנוכראה", "אבל", "גבי", "אחותו", "אימא", "מודה", "ליה", "לשמואל"]
def paragraph12 : List String := ["ואי", "איתמר", "בהך", "בהך", "קאמר", "שמואל", "אבל", "בהא", "אימא", "מודה", "ליה", "לרב", "צריכא"]

def words : List String := paragraph11 ++ paragraph12
abbrev ravPrevails (stranger : Bool) (sister : Bool) : Bool := stranger && !sister
abbrev needsBoth (statedForStranger statedForSister : Bool) : Bool := statedForStranger && statedForSister

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 1 = ["לשמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 9 = ["בהא", "קאמר", "רב", "דלא", "עבדי", "אינשי", "דיהבי", "מתנות", "לנוכראה"]) ∧
    (ravPrevails true false = true ∧ ravPrevails s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 13 = ["ואי", "איתמר", "בהך", "בהך", "קאמר", "שמואל", "אבל", "בהא", "אימא", "מודה", "ליה", "לרב", "צריכא"]) ∧
    (needsBoth true true = true ∧ needsBoth t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RavAndShmuelOnTheSisterAndTheRobber
