import VerifiedTalmud.Catalog
/-! 45a:7–8. For Yohanan ben Beroka the heir still swears. Direct instructions and oral notice are absent, but the documents might still record payment. Test whether the oath can truthfully be made. For Rabban Shimon ben Gamliel the witnesses attest a specific deathbed declaration of nonpayment. Assume an otherwise collectible note and let sworn mean a valid oath. -/
namespace Talmud.ThePosthumousHeirAndTheUnpaidNote
open Catalog

def paragraph7 : List String := ["כשם", "שאמרו", "הפוגמת", "כתובתה", "לא", "תפרע", "אלא", "בשבועה", "ועד", "אחד", "מעידה", "שהיא", "פרועה", "לא", "תפרע", "אלא", "בשבועה", "מנכסים", "משועבדים", "ומנכסי", "יתומים", "לא", "תפרע", "אלא", "בשבועה", "והנפרעת", "שלא", "בפניו", "לא", "תפרע", "אלא", "בשבועה", "וכן", "היתומים", "לא", "יפרעו", "אלא", "בשבועה"]
def paragraph8 : List String := ["שבועה", "שלא", "פקדנו", "אבא", "ולא", "אמר", "לנו", "אבא", "שלא", "מצינו", "בין", "שטרותיו", "של", "אבא", "ששטר", "זה", "פרוע", "ר'", "יוחנן", "בן", "ברוקה", "אומר", "אפי'", "נולד", "הבן", "לאחר", "מיתת", "האב", "הרי", "זה", "נשבע", "ונוטל", "א\"ר", "שמעון", "בן", "גמליאל", "אם", "יש", "עדים", "שאמר", "האב", "בשעת", "מיתתו", "שטר", "זה", "אינו", "פרוע", "הוא", "נוטל", "שלא", "בשבועה"]

def words : List String := paragraph7 ++ paragraph8
abbrev swear1462 (direction told record : Bool) := !(direction || told || record)
abbrev collect1462 (witnesses sworn : Bool) := witnesses || sworn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 55).take 4 = ["ר'", "יוחנן", "בן", "ברוקה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 71).take 3 = ["שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 32).take 6 = ["וכן", "היתומים", "לא", "יפרעו", "אלא", "בשבועה"] ∧
     (words.drop 38).take 17 = ["שבועה", "שלא", "פקדנו", "אבא", "ולא", "אמר", "לנו", "אבא", "שלא", "מצינו", "בין", "שטרותיו", "של", "אבא", "ששטר", "זה", "פרוע"] ∧
     (words.drop 60).take 10 = ["אפי'", "נולד", "הבן", "לאחר", "מיתת", "האב", "הרי", "זה", "נשבע", "ונוטל"]) ∧
    (swear1462 false false r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 74).take 15 = ["אם", "יש", "עדים", "שאמר", "האב", "בשעת", "מיתתו", "שטר", "זה", "אינו", "פרוע", "הוא", "נוטל", "שלא", "בשבועה"]) ∧
    (collect1462 w s ≠ collect1462 false s ↔ w = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.ThePosthumousHeirAndTheUnpaidNote
