import VerifiedTalmud.Catalog
/-! 60a:4–5. The flags mark a person stricken with leprosy and one in Rome; the custom gave such a person a distaff to sit in the market so that passers-by would pray. The first flag marks a divine giver, the second that something was given. The emperor’s daughter is not a catalog person. -/
namespace Talmud.GodGivesAndDoesNotTake
open Catalog

def paragraph4 : List String := ["א\"ל", "בת", "קיסר", "לר'", "יהושע", "בן", "חנניה", "אלהיכון", "נגרא", "הוא", "דכתיב", "(תהלים", "קד,", "ג)", "המקרה", "במים", "עליותיו", "אימא", "ליה", "דנעביד", "לי", "חדא", "מסתוריתא", "אמר", "לחיי", "בעא", "רחמי", "עלה", "ואינגעה", "אותבה", "בשוקא", "דרומי", "ויהבי", "לה", "מסתוריתא", "דהוו", "נהיגי", "דכל", "דמנגע", "ברומי", "יהבו", "ליה", "מסתוריתא", "ויתיב", "בשוקא", "וסתר", "דוללי", "כי", "היכי", "דליחזו", "אינשי", "וליבעי", "רחמי", "עליה"]
def paragraph5 : List String := ["יומא", "חד", "הוה", "קא", "חליף", "התם", "הות", "יתבא", "וסתרה", "דוללי", "בשוקא", "דרומאי", "אמר", "לה", "שפירתא", "מסתוריתא", "דיהב", "ליך", "אלהי", "אמרה", "ליה", "אימא", "ליה", "לאלהיך", "לשקול", "מאי", "דיהב", "לי", "אמר", "לה", "אלהא", "דידן", "מיהב", "יהיב", "משקל", "לא", "שקיל"]

def words : List String := paragraph4 ++ paragraph5
abbrev givenDistaff (stricken inRome : Bool) := stricken && inRome
abbrev takesBack (giverIsGod gave : Bool) := gave && !giverIsGod

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 4).take 3 = ["יהושע", "בן", "חנניה"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 37).take 6 = ["דכל", "דמנגע", "ברומי", "יהבו", "ליה", "מסתוריתא"]) ∧
    (givenDistaff true true = true ∧ givenDistaff false r = false ∧ givenDistaff s false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 84).take 7 = ["אלהא", "דידן", "מיהב", "יהיב", "משקל", "לא", "שקיל"]) ∧
    (takesBack true g = false ∧ takesBack false true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GodGivesAndDoesNotTake
