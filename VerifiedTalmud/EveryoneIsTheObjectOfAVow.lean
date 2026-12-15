import VerifiedTalmud.Catalog
/-! 2a:10–11. The first flag marks a child less than a month old, the second a case the mishna already lists by name. The clause adds the child under a month, who has no valuation but is still the object of a vow to give his worth; the mishna states it generally and explains it later. The first flag marks an heir bringing the offering of the deceased, the second the view of Rabbi Yehuda (bar Il’ai, the Tanna), who excludes the heir. The clause adds the heir, against Rabbi Yehuda. -/
namespace Talmud.EveryoneIsTheObjectOfAVow
open Catalog

def paragraph10 : List String := ["אי", "לאתויי", "פחות", "מבן", "חודש", "בהדיא", "קתני", "להו", "ואי", "לאתויי", "עובד", "כוכבים", "בהדיא", "קתני", "להו", "לעולם", "לאתויי", "פחות", "מבן", "חודש", "ותני", "והדר", "מפרש"]
def paragraph11 : List String := ["הכל", "סומכין", "לאתויי", "מאי", "לאתויי", "יורש", "ודלא", "כרבי", "יהודה"]

def words : List String := paragraph10 ++ paragraph11
abbrev subjectToVow (underMonth explicitClause : Bool) : Bool := underMonth || explicitClause
abbrev placesHands (heir followsYehuda : Bool) : Bool := !heir || !followsYehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 8 = ["לעולם", "לאתויי", "פחות", "מבן", "חודש", "ותני", "והדר", "מפרש"]) ∧
    (subjectToVow true e = true ∧ subjectToVow false e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 5 = ["לאתויי", "יורש", "ודלא", "כרבי", "יהודה"]) ∧
    (placesHands true false = true ∧ placesHands true true = false ∧ placesHands false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.EveryoneIsTheObjectOfAVow
