import VerifiedTalmud.Catalog
/-! 15a:4–5. For the rival wife herself, who had married by Beit Shammai’s ruling. The first flag is that she is a rival wife; the second that she married following Beit Shammai. They would become repulsive to their husbands, and the Torah’s ways are pleasant. The first flag is that they are already married; the second the principle of pleasant ways. -/
namespace Talmud.NahmanBarYitzhakOnTheRivalWives
open Catalog

def paragraph4 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "לא", "נצרכה", "אלא", "לצרה", "עצמה", "ומה", "נעשה", "הכי", "קאמר", "הנך", "צרות", "דב\"ה", "לב\"ש", "היכי", "נעביד", "להו"]
def paragraph5 : List String := ["ליחלצו", "מימאסי", "אגברייהו", "וכי", "תימא", "לימאסן", "(משלי", "ג,", "יז)", "דרכיה", "דרכי", "נועם", "וכל", "נתיבותיה", "שלום"]

def words : List String := paragraph4 ++ paragraph5
abbrev needsRemedy (rivalWife beitShammaiMarried : Bool) : Bool := rivalWife && beitShammaiMarried
abbrev halitzaRepulsive (alreadyMarried : Bool) (pleasantWays : Bool) : Bool := alreadyMarried && pleasantWays

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 5 = ["לא", "נצרכה", "אלא", "לצרה", "עצמה"]) ∧
    (needsRemedy true true = true ∧ needsRemedy r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 21).take 3 = ["ליחלצו", "מימאסי", "אגברייהו"]) ∧
    (halitzaRepulsive true true = true ∧ halitzaRepulsive false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NahmanBarYitzhakOnTheRivalWives
