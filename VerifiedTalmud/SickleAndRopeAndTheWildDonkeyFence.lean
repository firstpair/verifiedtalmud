import VerifiedTalmud.Catalog
/-! 36a:3–4. The first flag marks one holding the tools, the second that he claims to have bought the tree. A person is not so brazen as to cut a tree that is not his. The first flag marks land outside the fence, the second that he used it. Use there establishes no presumption, since the owner does not bother to protest what the wild donkeys will eat anyway. -/
namespace Talmud.SickleAndRopeAndTheWildDonkeyFence
open Catalog

def paragraph3 : List String := ["ואמר", "רב", "יהודה", "האי", "מאן", "דנקיט", "מגלא", "ותובליא", "ואמר", "איזיל", "איגזרה", "לדקלא", "דפלניא", "דזבנתיה", "מיניה", "מהימן", "לא", "חציף", "איניש", "למיגזר", "דקלא", "דלאו", "דיליה"]
def paragraph4 : List String := ["ואמר", "רב", "יהודה", "האי", "מאן", "דאחזיק", "מגודא", "דערודי", "ולבר", "לא", "הוי", "חזקה", "מאי", "טעמא", "מימר", "אמר", "כל", "דזרע", "נמי", "ערודי", "אכלי", "ליה"]

def words : List String := paragraph3 ++ paragraph4
abbrev credible (holdsTools claimsPurchase : Bool) : Bool := holdsTools && claimsPurchase
abbrev establishesPresumption (outsideFence used : Bool) : Bool := used && !outsideFence

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["ואמר", "רב", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 16).take 7 = ["לא", "חציף", "איניש", "למיגזר", "דקלא", "דלאו", "דיליה"]) ∧
    (credible true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 29).take 6 = ["מגודא", "דערודי", "ולבר", "לא", "הוי", "חזקה"]) ∧
    (establishesPresumption true u = false ∧ establishesPresumption false u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.SickleAndRopeAndTheWildDonkeyFence
