import VerifiedTalmud.Catalog
/-! 3a:2–3. Rabbi Yitzḥak’s reason. He is not linked because the paragraph does not settle which Rabbi Yitzḥak is meant. If a decree may not be added to a decree. The answer treats both as one decree. -/
namespace Talmud.DecreeUponDecree
open Catalog

def paragraph2 : List String := ["רבי", "יצחק", "אמר", "גזרה", "משום", "משקין", "שזבו"]
def paragraph3 : List String := ["אמר", "ליה", "אביי", "משקין", "שזבו", "טעמא", "מאי", "גזרה", "שמא", "יסחוט", "היא", "גופה", "גזרה", "ואנן", "ניקום", "ונגזור", "גזרה", "לגזרה", "כולה", "חדא", "גזרה", "היא"]

def words : List String := paragraph2 ++ paragraph3
abbrev eggForbidden (juiceDecree secondDecreeBarred : Bool) := juiceDecree && !secondDecreeBarred

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 4 = ["גזרה", "משום", "משקין", "שזבו"]) ∧
    (eggForbidden true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 20).take 5 = ["ואנן", "ניקום", "ונגזור", "גזרה", "לגזרה"]) ∧
    (eggForbidden true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DecreeUponDecree
