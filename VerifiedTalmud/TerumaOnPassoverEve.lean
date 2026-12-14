import VerifiedTalmud.Catalog
/-! 34a:7–8. Take the added fifth as one part where the principal is four, the reckoning that makes it a fifth of the total. That reckoning comes from outside this paragraph. The flag records that time is pressing, as with terumah of leavened food on the eve of Passover. -/
namespace Talmud.TerumaOnPassoverEve
open Catalog

def paragraph7 : List String := ["והרי", "תרומה", "דאין", "זמנו", "בהול", "וקפטר", "דתנן", "היה", "אוכל", "בתרומה", "ונודע", "שהוא", "בן", "גרושה", "או", "בן", "חלוצה", "רבי", "אליעזר", "מחייב", "קרן", "וחומש", "ורבי", "יהושע", "פוטר"]
def paragraph8 : List String := ["הא", "איתמר", "עלה", "אמר", "רב", "ביבי", "בר", "אביי", "הכא", "בתרומה", "בערב", "הפסח", "עסקינן", "דזמנה", "בהול"]

def words : List String := paragraph7 ++ paragraph8
abbrev exempt (pressed : Bool) := pressed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 3 = ["רבי", "אליעזר", "מחייב"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 22).take 3 = ["ורבי", "יהושע", "פוטר"]) else
  if p = «rav-bivi-b-abaye» then decide ((words.drop 30).take 3 = ["ביבי", "בר", "אביי"]) else
  false

theorem textualCase (k f : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 20).take 2 = ["קרן", "וחומש"]) ∧
    (k = 4 * f → k + f = 5 * f) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 34).take 6 = ["בתרומה", "בערב", "הפסח", "עסקינן", "דזמנה", "בהול"]) ∧
    (exempt p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TerumaOnPassoverEve
