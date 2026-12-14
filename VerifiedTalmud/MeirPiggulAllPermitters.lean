import VerifiedTalmud.Catalog
/-! 42b:2–3. As the valid offering is accepted only once all its permitting parts are offered, so is the unfit one: karet requires all of them. The first flag says all were offered, the second that the first presentation was already disqualified. Once his intention inside disqualified the blood, it is as if not presented; what he later sprinkles in the Sanctuary is mere water, so the permitting parts were never all offered. -/
namespace Talmud.MeirPiggulAllPermitters
open Catalog

def paragraph2 : List String := ["אמר", "מר", "רבי", "מאיר", "אומר", "פיגול", "וחייבין", "עליו", "כרת", "מכדי", "כרת", "לא", "מיחייב", "עד", "שיקרבו", "כל", "מתיריו", "דאמר", "מר", "כהרצאת", "כשר", "כך", "הרצאת", "פסול", "מה", "הרצאת", "כשר", "עד", "שיקרבו", "כל", "מתיריו", "אף", "הרצאת", "פסול", "עד", "שיקרבו", "כל", "מתיריו"]
def paragraph3 : List String := ["והא", "כיון", "דחשיב", "ביה", "בפנים", "פסולה", "כמאן", "דלא", "אדי", "דמי", "כי", "הדר", "מדי", "בהיכל", "מיא", "בעלמא", "הוא", "דקא", "אדי"]

def words : List String := paragraph2 ++ paragraph3
abbrev karetLiable (allOffered firstPresentationInvalid : Bool) : Bool := allOffered && !firstPresentationInvalid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 4 = ["רבי", "מאיר", "אומר", "פיגול"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 7 = ["מה", "הרצאת", "כשר", "עד", "שיקרבו", "כל", "מתיריו"]) ∧
    (karetLiable false x = false ∧ karetLiable true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 48).take 9 = ["כי", "הדר", "מדי", "בהיכל", "מיא", "בעלמא", "הוא", "דקא", "אדי"]) ∧
    (karetLiable true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeirPiggulAllPermitters
