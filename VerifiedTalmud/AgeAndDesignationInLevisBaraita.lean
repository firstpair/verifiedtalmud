import VerifiedTalmud.Catalog
/-! 48b:6–13. The baraita rejects both substitutions. The separate rule for voluntary and obligatory burnt offerings does not itself authorize this exchange. Levi distinguishes incorrect designation from incorrect age for the nazirite and leper. The subsequent analogy between different guilt offerings is a challenge. -/
namespace Talmud.AgeAndDesignationInLevisBaraita
open Catalog

def paragraph6 : List String := ["מיתיבי", "אשם", "בן", "שנה", "והביא", "בן", "שתים", "בן", "שתים", "והביא", "בן", "שנה", "פסולין", "ותעובר", "צורתן", "ויצאו", "לבית", "השרפה"]
def paragraph7 : List String := ["אבל", "עולת", "נזיר", "ועולת", "יולדת", "ועולת", "מצורע", "שהיו", "בני", "שתי", "שנים", "ושחטן", "כשרין"]
def paragraph8 : List String := ["כללו", "של", "דבר", "כל", "הכשר", "בעולת", "נדבה", "כשר", "בעולת", "חובה", "וכל", "הפסול", "בחטאת", "פסול", "באשם", "חוץ", "משלא", "לשמו"]
def paragraph9 : List String := ["האי", "תנא", "תנא", "דבי", "לוי", "הוא"]
def paragraph10 : List String := ["תא", "שמע", "דתני", "לוי", "אשם", "נזיר", "ואשם", "מצורע", "ששחטן", "שלא", "לשמן", "כשרים", "ולא", "עלו", "לבעלים", "לשום", "חובה"]
def paragraph11 : List String := ["שחטן", "מחוסר", "זמן", "בבעלים", "או", "שהיו", "בני", "שתי", "שנים", "ושחטן", "פסולין"]
def paragraph12 : List String := ["ואם", "איתא", "ליגמר", "משלמים", "שלמים", "משלמים", "גמר", "אשם", "משלמים", "לא", "גמר"]
def paragraph13 : List String := ["ואי", "גמר", "שלמים", "משלמים", "ליגמר", "נמי", "אשם", "מאשם", "אשם", "נזיר", "ואשם", "מצורע", "מאשם", "גזילות", "ואשם", "מעילות", "או", "אשם", "גזילות", "ואשם", "מעילות", "מאשם", "נזיר", "ואשם", "מצורע"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev guilt292 (required actual : Nat) (proper : Bool) := (decide (actual = required), decide (actual = required) && proper)

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 53).take 1 = ["לוי"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 1).take 12 = ["אשם", "בן", "שנה", "והביא", "בן", "שתים", "בן", "שתים", "והביא", "בן", "שנה", "פסולין"] ∧
     (words.drop 34).take 7 = ["כל", "הכשר", "בעולת", "נדבה", "כשר", "בעולת", "חובה"]) ∧
    (guilt292 1 2 true = (false,false) ∧ guilt292 2 1 true = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 57).take 2 = ["דתני", "לוי"] ∧
     (words.drop 64).take 8 = ["שלא", "לשמן", "כשרים", "ולא", "עלו", "לבעלים", "לשום", "חובה"] ∧
     (words.drop 76).take 7 = ["או", "שהיו", "בני", "שתי", "שנים", "ושחטן", "פסולין"]) ∧
    (guilt292 1 1 p = (true,false) ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AgeAndDesignationInLevisBaraita
