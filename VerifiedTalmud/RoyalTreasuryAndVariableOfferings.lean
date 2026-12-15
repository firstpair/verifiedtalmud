import VerifiedTalmud.Catalog
/-! 9a:1–3. Model the stated exclusions as independent guarantees against impoverishment, including the proposed support by fellow priests. Follow the treasury reply by testing whether personal resources persist independently of office. Leave Ravina unnumbered. -/
namespace Talmud.RoyalTreasuryAndVariableOfferings
open Catalog

def paragraph1 : List String := ["(ויקרא", "ה,", "ז)", "לא", "תגיע", "ידו", "ונאמר", "(ויקרא", "ה,", "יא)", "לא", "תשיג", "ידו", "מי", "שבא", "לידי", "עניות", "ועשירות", "יצא", "נשיא", "ומשיח", "שאין", "באין", "לידי", "עניות"]
def paragraph2 : List String := ["נשיא", "דכתיב", "(ויקרא", "ד,", "כב)", "ועשה", "אחת", "מכל", "מצות", "ה'", "אלהיו", "מי", "שאין", "על", "גביו", "אלא", "ה'", "אלהיו", "משיח", "דכתיב", "(ויקרא", "כא,", "י)", "והכהן", "הגדול", "מאחיו", "שהוא", "גדול", "מאחיו", "בנוי", "בכח", "בחכמה", "ובעושר", "אחרים", "אומרים", "מנין", "שאם", "אין", "לו", "גדלהו", "משל", "אחיו", "ת\"ל", "והכהן", "הגדול", "מאחיו", "אשר", "יוצק", "על", "ראשו", "גדלהו", "מאחיו"]
def paragraph3 : List String := ["בעא", "מיניה", "רבינא", "מר\"נ", "בר", "יצחק", "נשיא", "שנצטרע", "מהו", "מידחא", "דחי", "או", "מיפטר", "פטיר", "א\"ל", "דילך", "או", "דגזא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev eligible (royalResources priestlySupport : Bool) := !(royalResources || priestlySupport)
abbrev resources (reigning privateTreasure : Bool) := reigning || privateTreasure

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 80).take 3 = ["מר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 13).take 12 = ["מי", "שבא", "לידי", "עניות", "ועשירות", "יצא", "נשיא", "ומשיח", "שאין", "באין", "לידי", "עניות"] ∧
     (words.drop 64).take 3 = ["גדלהו", "משל", "אחיו"]) ∧
    (eligible true p = false ∧ eligible p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 77).take 9 = ["בעא", "מיניה", "רבינא", "מר\"נ", "בר", "יצחק", "נשיא", "שנצטרע", "מהו"] ∧
     (words.drop 91).take 4 = ["א\"ל", "דילך", "או", "דגזא"]) ∧
    (eligible (resources false t) false = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RoyalTreasuryAndVariableOfferings
