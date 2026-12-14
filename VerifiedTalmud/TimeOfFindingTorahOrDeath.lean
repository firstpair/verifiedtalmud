import VerifiedTalmud.Catalog
/-! 8a:11–13. Reading 1 is Torah, Rabbi Natan’s reading in the previous paragraph; reading 2 is death. Other readings in the passage are left at 0. The letters ת ו צ א ו ת have the values 400, 6, 90, 1, 6 and 400, which sum to the nine hundred and three kinds of death the baraita lists. -/
namespace Talmud.TimeOfFindingTorahOrDeath
open Catalog

def paragraph11 : List String := ["ר'", "נתן", "אומר", "לעת", "מצא", "זו", "תורה", "שנאמר", "(משלי", "ח,", "לה)", "כי", "מוצאי", "מצא", "חיים", "וגו'"]
def paragraph12 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "לעת", "מצא", "זו", "מיתה", "שנא'", "(תהלים", "סח,", "כא)", "למות", "תוצאות"]
def paragraph13 : List String := ["תניא", "נמי", "הכי", "תשע", "מאות", "ושלשה", "מיני", "מיתה", "נבראו", "בעולם", "שנאמר", "למות", "תוצאות", "תוצאות", "בגימטריא", "הכי", "הוו", "קשה", "שבכלן", "אסכרא", "ניחא", "שבכלן", "נשיקה", "אסכרא", "דמיא", "כחיזרא", "בגבבא", "דעמרא", "דלאחורי", "נשרא", "ואיכא", "דאמרי", "כפיטורי", "בפי", "ושט", "נשיקה", "דמיא", "כמשחל", "בניתא", "מחלבא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev timeOfFinding (p : Person) : Nat := if p = «rabbi-natan-habavli» then 1 else if p = «rav-nahman-b-yitzhak» then 2 else 0
abbrev totzaot : List Nat := [400, 6, 90, 1, 6, 400]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 0).take 4 = ["ר'", "נתן", "אומר", "לעת"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 16).take 5 = ["רב", "נחמן", "בר", "יצחק", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 16).take 9 = ["רב", "נחמן", "בר", "יצחק", "אמר", "לעת", "מצא", "זו", "מיתה"]) ∧
    (timeOfFinding «rav-nahman-b-yitzhak» = 2 ∧ timeOfFinding «rabbi-natan-habavli» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 44).take 4 = ["תוצאות", "בגימטריא", "הכי", "הוו"]) ∧
    (totzaot.sum = 903) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TimeOfFindingTorahOrDeath
