import VerifiedTalmud.Catalog
/-! 2a:1, 2a:4, 2a:5–7, 2a:8–9. MODELING. In order, distinguish vowing a fixed valuation, being valued, vowing an assessed amount and being the subject of an assessment. For the listed examples, competence governs both acts of vowing. Eligibility for a fixed value is separate. SOURCE. Allow the near-adult who understands the vow. Relative to a rule limited to adults the extension matters only in the additional case. SOURCE. The appeal to persons defeats the proposed dependence on a market price. Assume all other age and class conditions separately. The two proposed groups already appear explicitly. The next line returns to the child under a month. In the role model that child may be the subject of assessment despite having no fixed value or capacity to vow. -/
namespace Talmud.WhoCanVowAndWhoCanBeValued
open Catalog

def paragraph1 : List String := ["מתני׳", "הכל", "מעריכין", "ונערכין", "נודרין", "ונידרין", "כהנים", "לוים", "וישראלים", "נשים", "ועבדים"]
def paragraph4 : List String := ["גמ׳", "הכל", "מעריכין", "לאתויי", "מאי", "לאתויי", "מופלא", "סמוך", "לאיש"]
def paragraph5 : List String := ["נערכין", "לאתויי", "מאי", "לאתויי", "מנוול", "ומוכה", "שחין"]
def paragraph6 : List String := ["סד\"א", "נדר", "בערכך", "כתיב", "כל", "שישנו", "בדמים", "ישנו", "בערכין", "וכל", "שאינו", "בדמים", "אינו", "בערכין"]
def paragraph7 : List String := ["קמ\"ל", "נפשות", "כל", "דהו"]
def paragraph8 : List String := ["נודרין", "לאתויי", "מאי", "נידרין", "איצטריך", "ליה"]
def paragraph9 : List String := ["נידרין", "לאתויי", "מאי", "אי", "לאתויי", "טומטום", "ואנדרוגינוס", "בהדיא", "קתני", "להו", "ואי", "לאתויי", "חרש", "שוטה", "וקטן", "בהדיא", "קתני", "להו"]
def context2ap2 : List String := ["טומטום", "ואנדרוגינוס", "נודרין", "ונידרין", "ומעריכין", "אבל", "לא", "נערכין", "שאינו", "נערך", "אלא", "הזכר", "ודאי", "ונקבה", "ודאית"]
def context2ap3 : List String := ["חרש", "שוטה", "וקטן", "נידרין", "ונערכין", "אבל", "לא", "נודרין", "ולא", "מעריכין", "מפני", "שאין", "בהם", "דעת:"]
def context2ap10 : List String := ["אי", "לאתויי", "פחות", "מבן", "חודש", "בהדיא", "קתני", "להו", "ואי", "לאתויי", "עובד", "כוכבים", "בהדיא", "קתני", "להו", "לעולם", "לאתויי", "פחות", "מבן", "חודש", "ותני", "והדר", "מפרש"]
def words : List String := paragraph1 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9

def roles (competent fixedClass : Bool) := (competent, fixedClass, competent, true)
def undertake (adult nearUnderstands : Bool) := adult || nearUnderstands
def assessed (classEligible _hasPrice : Bool) := classEligible

theorem fourRoles (c f : Bool) :
    ((context2ap2.drop 4).take 4 = ["ומעריכין", "אבל", "לא", "נערכין"] ∧
     (context2ap3.drop 3).take 5 = ["נידרין", "ונערכין", "אבל", "לא", "נודרין"] ∧
     (words.drop 1).take 5 = ["הכל", "מעריכין", "ונערכין", "נודרין", "ונידרין"]) ∧
    (roles c f = (c,f,c,true) ∧ roles true false ≠ roles false true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

theorem nearMajority (adult understands : Bool) :
    ((words.drop 16).take 4 = ["לאתויי", "מופלא", "סמוך", "לאיש"]) ∧
    (undertake adult understands ≠ adult ↔ adult = false ∧ understands = true) := by
  refine ⟨by decide, ?_⟩
  cases adult <;> cases understands <;> decide

theorem price (eligible : Bool) :
    ((words.drop 23).take 4 = ["לאתויי", "מנוול", "ומוכה", "שחין"] ∧
     (words.drop 36).take 5 = ["וכל", "שאינו", "בדמים", "אינו", "בערכין"] ∧
     (words.drop 41).take 4 = ["קמ\"ל", "נפשות", "כל", "דהו"]) ∧
    (assessed eligible false = assessed eligible true ∧ assessed true false = true) := by
  refine ⟨by decide, ?_⟩
  cases eligible <;> decide

theorem passive :
    ((context2ap10.drop 15).take 5 = ["לעולם", "לאתויי", "פחות", "מבן", "חודש"] ∧
     (words.drop 48).take 3 = ["נידרין", "איצטריך", "ליה"] ∧
     (words.drop 54).take 4 = ["אי", "לאתויי", "טומטום", "ואנדרוגינוס"] ∧
     (words.drop 61).take 5 = ["ואי", "לאתויי", "חרש", "שוטה", "וקטן"]) ∧
    (roles false false = (false,false,false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoCanVowAndWhoCanBeValued
