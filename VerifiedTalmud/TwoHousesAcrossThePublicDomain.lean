import VerifiedTalmud.Catalog
/-! 117a:6–7. He may set side posts or beams on each side and carry between them; the Sages answered that the public domain is not joined in this way. The Tanna is Rabbi Yehuda bar Ilai. On Rabba’s view the Rabbis permit carrying in a closed alley, so food and drink should also be rescued into it; the flags mark the closed alley and food or drink. -/
namespace Talmud.TwoHousesAcrossThePublicDomain
open Catalog

def paragraph6 : List String := ["ותרוייהו", "אליבא", "דרבי", "יהודה", "דתניא", "יתר", "על", "כן", "אמר", "ר'", "יהודה", "מי", "שיש", "לו", "שני", "בתים", "בשני", "צדי", "ר\"ה", "עושה", "לחי", "מיכן", "ולחי", "מיכן", "או", "קורה", "מיכן", "וקורה", "מיכן", "ונושא", "ונותן", "באמצע", "אמרו", "לו", "אין", "מערבין", "רה\"ר", "בכך"]
def paragraph7 : List String := ["א\"ל", "אביי", "לדידך", "נמי", "לרבנן", "נציל", "לתוכו", "אוכלין", "ומשקין"]

def words : List String := paragraph6 ++ paragraph7
abbrev carryBetween (sidePosts sagesView : Bool) : Bool := sidePosts && !sagesView
abbrev rescueInto (closedAlley foodDrink : Bool) : Bool := closedAlley && foodDrink

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 2 = ["יהודה", "מי"]) else
  if p = «abaye» then decide ((words.drop 39).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 19).take 5 = ["עושה", "לחי", "מיכן", "ולחי", "מיכן"]) ∧
    (carryBetween true false = true ∧ carryBetween true true = false ∧ carryBetween false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 43).take 4 = ["נציל", "לתוכו", "אוכלין", "ומשקין"]) ∧
    (rescueInto c f = true ↔ c = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

end Talmud.TwoHousesAcrossThePublicDomain
