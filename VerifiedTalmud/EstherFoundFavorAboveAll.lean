import VerifiedTalmud.Catalog
/-! 13a:19–21. The first flag marks going in the evening, the second returning in the morning. From this criticism of Ahasuerus we learn a praise: he did not use his bed by day. The first flag marks preference over the women, the second over the virgins. Rav: he sought both tastes, and Esther surpassed both. -/
namespace Talmud.EstherFoundFavorAboveAll
open Catalog

def paragraph19 : List String := ["בערב", "היא", "באה", "ובבקר", "היא", "שבה", "אמר", "רבי", "יוחנן", "מגנותו", "של", "אותו", "רשע", "למדנו", "שבחו", "שלא", "היה", "משמש", "מטתו", "ביום"]
def paragraph20 : List String := ["ותהי", "אסתר", "נשאת", "חן", "אר\"א", "מלמד", "שלכל", "אחד", "ואחד", "נדמתה", "לו", "כאומתו", "ותלקח", "אסתר", "אל", "המלך", "אחשורוש", "אל", "בית", "מלכותו", "בחדש", "העשירי", "הוא", "חדש", "טבת", "ירח", "שנהנה", "גוף", "מן", "הגוף"]
def paragraph21 : List String := ["ויאהב", "המלך", "את", "אסתר", "מכל", "הנשים", "ותשא", "חן", "וחסד", "לפניו", "מכל", "הבתולות", "אמר", "רב", "ביקש", "לטעום", "טעם", "בתולה", "טעם", "טעם", "בעולה", "טעם"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev usedBedByDay (wentEvening returnedMorning : Bool) := !(wentEvening && returnedMorning)
abbrev preferred (beatsWomen beatsVirgins : Bool) := beatsWomen && beatsVirgins

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 4 = ["אמר", "רבי", "יוחנן", "מגנותו"]) else
  if p = «ahasuerus» then decide ((words.drop 35).take 2 = ["המלך", "אחשורוש"]) else
  if p = «esther» then decide ((words.drop 52).take 3 = ["את", "אסתר", "מכל"]) else
  if p = «rav» then decide ((words.drop 62).take 3 = ["אמר", "רב", "ביקש"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «esther» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["בערב", "היא", "באה", "ובבקר", "היא", "שבה"]) ∧
    (usedBedByDay true true = false ∧ usedBedByDay false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «esther» = true ∧
     inPassage «rav» = true ∧
     (words.drop 50).take 6 = ["ויאהב", "המלך", "את", "אסתר", "מכל", "הנשים"]) ∧
    (preferred true true = true ∧ preferred w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.EstherFoundFavorAboveAll
