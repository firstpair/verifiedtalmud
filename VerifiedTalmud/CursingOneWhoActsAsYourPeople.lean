import VerifiedTalmud.Catalog
/-! 8b:15–16. The first flag marks that he cursed the victim, the second that the victim acts as “your people” do. He is exiled when he killed a Jew unintentionally and flogged when he cursed him, for a Jew acts as one of “your people”. The flags are as above. “You shall not curse a ruler among your people” speaks of one who acts as your people do, so cursing one who does not is not flogged. -/
namespace Talmud.CursingOneWhoActsAsYourPeople
open Catalog

def paragraph15 : List String := ["הכל", "גולין", "על", "ידי", "ישראל", "וכו':", "הכל", "גולין", "על", "ידי", "ישראל", "לאיתויי", "מאי?", "לאיתויי", "עבד", "וכותי", "תנינא", "להא", "דת\"ר", "עבד", "וכותי", "גולה", "ולוקה", "ע\"י", "ישראל", "וישראל", "גולה", "ולוקה", "ע\"י", "כותי", "ועבד"]
def paragraph16 : List String := ["בשלמא", "עבד", "וכותי", "גולה", "ע\"י", "ישראל", "ולוקה", "גולה", "דקטליה", "ולוקה", "דלטייה", "אלא", "ישראל", "גולה", "ולוקה", "ע\"י", "כותי", "בשלמא", "גולה", "דקטליה", "אלא", "לוקה", "אמאי", "דלטייה", "(שמות", "כב,", "כז)", "ונשיא", "בעמך", "לא", "תאור", "בעושה", "מעשה", "עמך"]

def words : List String := paragraph15 ++ paragraph16
abbrev flogged (cursed victimActsAsYourPeople : Bool) : Bool := cursed && victimActsAsYourPeople

theorem textualCase (c : Bool) :
    ((words.drop 38).take 4 = ["גולה", "דקטליה", "ולוקה", "דלטייה"]) ∧
    (flogged c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 62).take 3 = ["בעושה", "מעשה", "עמך"]) ∧
    (flogged c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CursingOneWhoActsAsYourPeople
