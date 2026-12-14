import VerifiedTalmud.Catalog
/-! 14a:6–8. Reish Lakish says Rabbi Shimon agrees for the inner sin offerings, whose carrying cannot be omitted. The first flag marks an inner sin offering and the second a carrying that cannot be dispensed with. The first flag marks intent beyond its time and the second intent not for its own sake. Whatever disqualifies a peace offering disqualifies a sin offering, and intent not for its own sake already disqualifies the sin offering. -/
namespace Talmud.ThoughtWhileCarryingInnerBlood
open Catalog

def paragraph6 : List String := ["רבי", "שמעון", "מכשיר", "בהילוך:", "א\"ר", "שמעון", "בן", "לקיש", "מודה", "רבי", "שמעון", "בהולכת", "חטאות", "הפנימיות", "שמחשבה", "פוסלת", "בהו", "הואיל", "ועבודה", "שאין", "יכול", "לבטלה"]
def paragraph7 : List String := ["והאמר", "רבי", "שמעון", "כל", "שאינו", "על", "מזבח", "החיצון", "כשלמים", "אין", "חייבין", "עליו", "משום", "פיגול"]
def paragraph8 : List String := ["א\"ר", "יוסי", "ברבי", "חנינא", "מודה", "היה", "לפסול", "מקל", "וחומר", "ומה", "שלא", "לשמן", "שהוכשרו", "בשלמים", "פסול", "בחטאת", "חוץ", "לזמנו", "שפוסל", "בשלמים", "אינו", "דין", "שיפסול", "בחטאות"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev disqualifiesCarrying (innerSinOffering cannotOmit : Bool) := innerSinOffering && cannotOmit
abbrev disqPeace (outOfTime notForSake : Bool) := outOfTime
abbrev disqSin (outOfTime notForSake : Bool) := outOfTime || notForSake

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["שמעון", "מכשיר"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 37).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase (i c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 17).take 5 = ["הואיל", "ועבודה", "שאין", "יכול", "לבטלה"]) ∧
    (disqualifiesCarrying i c = true ↔ i = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

theorem consequence (o n : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 45).take 7 = ["ומה", "שלא", "לשמן", "שהוכשרו", "בשלמים", "פסול", "בחטאת"]) ∧
    ((disqPeace o n = true → disqSin o n = true) ∧ disqSin false true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases n <;> decide

end Talmud.ThoughtWhileCarryingInnerBlood
