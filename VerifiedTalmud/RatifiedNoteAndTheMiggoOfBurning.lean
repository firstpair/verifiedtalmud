import VerifiedTalmud.Catalog
/-! 31b:1–2. The first flag says the note was ratified in court, the second that she could have burned it. Unratified, her power to burn it would make her credible. Same flags. Once the note was ratified in court the argument “she could have burned it” is not applied. The respondent is Rav Naḥman per the English; the Hebrew does not name him here. -/
namespace Talmud.RatifiedNoteAndTheMiggoOfBurning
open Catalog

def paragraph1 : List String := ["קלתיה"]
def paragraph2 : List String := ["כיון", "דאיתחזק", "בבי", "דינא", "איבעיא", "קלתיה", "לא", "אמרינן"]

def words : List String := paragraph1 ++ paragraph2
abbrev believed (ratified couldBurn : Bool) : Bool := couldBurn && !ratified

theorem textualCase (c : Bool) :
    ((words.drop 0).take 1 = ["קלתיה"]) ∧
    (believed false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 1).take 8 = ["כיון", "דאיתחזק", "בבי", "דינא", "איבעיא", "קלתיה", "לא", "אמרינן"]) ∧
    (believed true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RatifiedNoteAndTheMiggoOfBurning
