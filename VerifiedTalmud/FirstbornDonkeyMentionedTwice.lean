import VerifiedTalmud.Catalog
/-! 6a:1–2. The first flag marks a donkey, the second a horse or camel. Firstborn of donkeys, said twice, excludes horses and camels. With one mention, the donkey would be an item that left the generalization to teach about the whole of it. The number is the count of mentions of firstborn of a donkey. -/
namespace Talmud.FirstbornDonkeyMentionedTwice
open Catalog

def paragraph1 : List String := ["תלמוד", "לומר", "פטר", "חמור", "פטר", "חמור", "שני", "פעמים", "פטרי", "חמורים", "אמרתי", "לך", "ולא", "פטרי", "סוסים", "וגמלים"]
def paragraph2 : List String := ["פריך", "רב", "אחאי", "אי", "כתב", "רחמנא", "חד", "הוה", "אמינא", "דבר", "שהיה", "בכלל", "ויצא", "מן", "הכלל", "ללמד", "לא", "ללמד", "על", "עצמו", "יצא", "אלא", "ללמד", "על", "הכלל", "כולו", "יצא", "ולעולם", "בשה"]

def words : List String := paragraph1 ++ paragraph2
abbrev subjectToRedemption (isDonkey isHorseOrCamel : Bool) : Bool := isDonkey && !isHorseOrCamel
abbrev excludesOthers (mentions : Nat) : Bool := decide (2 ≤ mentions)

def inPassage (p : Person) : Bool :=
  if p = «rav-achai» then decide ((words.drop 16).take 3 = ["פריך", "רב", "אחאי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-achai» = true ∧
     (words.drop 10).take 6 = ["אמרתי", "לך", "ולא", "פטרי", "סוסים", "וגמלים"]) ∧
    (subjectToRedemption false h = false ∧ subjectToRedemption true false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav-achai» = true ∧
     (words.drop 16).take 9 = ["פריך", "רב", "אחאי", "אי", "כתב", "רחמנא", "חד", "הוה", "אמינא"]) ∧
    (excludesOthers 1 = false ∧ excludesOthers 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornDonkeyMentionedTwice
