import VerifiedTalmud.Catalog
/-! 52b:12–13. A true flag marks the people of the condemned city, whose verse says “by the edge of the sword”. The murderer is the other class, and his source is what the passage asks for. The first flag records that vengeance is written of the murderer; the second that another verse joins vengeance to a sword. Both are needed for the inference. -/
namespace Talmud.MurdererBySword
open Catalog

def paragraph12 : List String := ["והא", "דתנן", "באידך", "פירקין", "אלו", "הן", "הנהרגין", "הרוצח", "ואנשי", "עיר", "הנדחת", "בשלמא", "עיר", "הנדחת", "כתיב", "בהו", "(דברים", "יג,", "טז)", "לפי", "חרב", "אלא", "רוצח", "מנלן"]
def paragraph13 : List String := ["דתניא", "(שמות", "כא,", "כ)", "נקם", "ינקם", "נקימה", "זו", "איני", "יודע", "מה", "הוא", "כשהוא", "אומר", "(ויקרא", "כו,", "כה)", "והבאתי", "עליכם", "חרב", "נוקמת", "נקם", "ברית", "הוי", "אומר", "נקימה", "זו", "סייף"]

def words : List String := paragraph12 ++ paragraph13
abbrev verseExplicit (condemnedCity : Bool) := condemnedCity
abbrev sword (vengeance covenantSword : Bool) := vengeance && covenantSword

theorem textualCase (c : Bool) :
    ((words.drop 11).take 5 = ["בשלמא", "עיר", "הנדחת", "כתיב", "בהו"]) ∧
    (verseExplicit c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (v s : Bool) :
    ((words.drop 47).take 5 = ["הוי", "אומר", "נקימה", "זו", "סייף"]) ∧
    (sword v s = true ↔ v = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

end Talmud.MurdererBySword
