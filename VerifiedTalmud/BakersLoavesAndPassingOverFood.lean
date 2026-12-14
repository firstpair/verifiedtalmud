import VerifiedTalmud.Catalog
/-! 23a:3–4. The first flag marks a baker’s loaves, the second loaves that are recognizable as someone’s. A householder’s loaves are recognizable, a baker’s are alike. The first flag marks a sign that tends to be trampled, the second that people do not pass over food. There the loaves are not trampled because people avoid stepping on food, so the sign survives. -/
namespace Talmud.BakersLoavesAndPassingOverFood
open Catalog

def paragraph3 : List String := ["ת\"ש", "ככרות", "של", "נחתום", "הרי", "אלו", "שלו", "הא", "של", "בעל", "הבית", "חייב", "להכריז", "של", "בעל", "הבית", "מאי", "טעמא", "כיון", "דאית", "בהו", "סימן", "דמידע", "ידיע", "רפתא", "דאיניש", "איניש", "הוא", "ולא", "שנא", "רשות", "הרבים", "ולא", "שנא", "רשות", "היחיד", "נוטל", "ומכריז", "אלמא", "סימן", "העשוי", "לידרס", "הוי", "סימן", "תיובתא", "דרבה"]
def paragraph4 : List String := ["אמר", "לך", "רבה", "התם", "היינו", "טעמא", "משום", "דאין", "מעבירין", "על", "האוכלין", "והא", "איכא", "נכרים", "נכרים", "חיישי", "לכשפים", "והאיכא", "בהמה", "וכלבים", "באתרא", "דלא", "שכיחי", "בהמה", "וכלבים"]

def words : List String := paragraph3 ++ paragraph4
abbrev mustAnnounce (baker identifiable : Bool) := !baker && identifiable
abbrev signSurvives (madeToBeTrampled peopleAvoidFood : Bool) := !madeToBeTrampled || peopleAvoidFood

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 46).take 3 = ["אמר", "לך", "רבה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 5 = ["של", "בעל", "הבית", "חייב", "להכריז"]) ∧
    (mustAnnounce false true = true ∧ mustAnnounce true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 52).take 5 = ["משום", "דאין", "מעבירין", "על", "האוכלין"]) ∧
    (signSurvives true true = true ∧ signSurvives true false = false ∧ signSurvives false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BakersLoavesAndPassingOverFood
