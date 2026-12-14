import VerifiedTalmud.Catalog
/-! 11b:6–8. The first flag marks a bill of divorce rather than manumission, the second Rabbi Meir’s view, named here only by abbreviation and not linked. The Rabbis hold that a benefit may be conferred in a person’s absence, so manumission cannot be retracted. A master may decline to feed his slave, but a husband must feed his wife, so the slave loses no claim by being freed. -/
namespace Talmud.RetractingDivorceOrManumission
open Catalog

def paragraph6 : List String := ["מתני׳", "האומר", "תן", "גט", "זה", "לאשתי", "ושטר", "שחרור", "זה", "לעבדי", "אם", "רצה", "לחזור", "בשניהן", "יחזור", "דברי", "ר\"מ"]
def paragraph7 : List String := ["וחכ\"א", "בגיטי", "נשים", "אבל", "לא", "בשחרורי", "עבדים", "לפי", "שזכין", "לאדם", "שלא", "בפניו", "ואין", "חבין", "לו", "אלא", "בפניו"]
def paragraph8 : List String := ["שאם", "ירצה", "שלא", "לזון", "את", "עבדו", "רשאי", "ושלא", "לזון", "את", "אשתו", "אינו", "רשאי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev mayRetract (isDivorce meirView : Bool) := isDivorce || meirView
abbrev mustFeed (isWife isSlave : Bool) := isWife && !isSlave

theorem textualCase (m : Bool) :
    ((words.drop 10).take 5 = ["אם", "רצה", "לחזור", "בשניהן", "יחזור"] ∧
     (words.drop 18).take 6 = ["בגיטי", "נשים", "אבל", "לא", "בשחרורי", "עבדים"]) ∧
    (mayRetract true m = true ∧ mayRetract false true = true ∧ mayRetract false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    ((words.drop 34).take 13 = ["שאם", "ירצה", "שלא", "לזון", "את", "עבדו", "רשאי", "ושלא", "לזון", "את", "אשתו", "אינו", "רשאי"]) ∧
    (mustFeed true false = true ∧ mustFeed false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RetractingDivorceOrManumission
