import VerifiedTalmud.Catalog
/-! 168a:2–3. The first flag marks a Torah scholar, the second that he looked carefully at the woman. A scholar may retract only because he does not usually look closely; once he did check, he checked. The first flag marks a scholar, the second that he takes an unlearned man along to recognize her, lest another woman be substituted. -/
namespace Talmud.ScholarWhoDidCheck
open Catalog

def paragraph2 : List String := ["ההוא", "תברא", "דהוה", "חתים", "עליה", "רב", "ירמיה", "בר", "אבא", "אמרה", "ליה", "לאו", "אנא", "הואי", "אמר", "לה", "איברא", "אנת", "הות", "אמר", "אביי", "אע\"ג", "דצורבא", "מרבנן", "לאו", "אורחיה", "למידק", "כיון", "דדק", "דק"]
def paragraph3 : List String := ["אמר", "אביי", "האי", "צורבא", "מרבנן", "דאזיל", "לקדושי", "איתתא", "נידבר", "עם", "הארץ", "בהדיה", "דלמא", "מחלפו", "לה", "מיניה:"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayRetract (scholar checkedCarefully : Bool) : Bool := scholar && !checkedCarefully
abbrev identified (scholar bringsCommoner : Bool) : Bool := !scholar || bringsCommoner

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 5).take 4 = ["רב", "ירמיה", "בר", "אבא"]) else
  if p = «abaye» then decide ((words.drop 30).take 4 = ["אמר", "אביי", "האי", "צורבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 27).take 3 = ["כיון", "דדק", "דק"]) ∧
    (mayRetract true true = false ∧ mayRetract true false = true ∧ mayRetract false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s b : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 38).take 4 = ["נידבר", "עם", "הארץ", "בהדיה"]) ∧
    (identified true b = b ∧ (identified s b = false ↔ s = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.ScholarWhoDidCheck
