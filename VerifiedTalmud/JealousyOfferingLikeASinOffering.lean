import VerifiedTalmud.Catalog
/-! 4a:7–8. The flags mark the word “iniquity” written of the offering and its analogy to a sin offering. A tanna taught before Rav Naḥman that the surplus buys communal gift offerings. The flags mark a jealousy offering and the analogy to a sin offering. Rav Naḥman: like a sin offering, it is disqualified not for its own sake. -/
namespace Talmud.JealousyOfferingLikeASinOffering
open Catalog

def paragraph7 : List String := ["דתני", "תנא", "קמיה", "דרב", "נחמן", "מנחת", "קנאות", "מותרה", "נדבה"]
def paragraph8 : List String := ["א\"ל", "שפיר", "קאמרת", "(במדבר", "ה,", "טו)", "מזכרת", "עון", "כתיב", "בה", "ובחטאת", "כתיב", "(ויקרא", "י,", "יז)", "ואותה", "נתן", "לכם", "לשאת", "את", "עון", "העדה", "מה", "חטאת", "מותרה", "נדבה", "אף", "מנחת", "קנאות", "מותרה", "נדבה", "וכחטאת", "מה", "חטאת", "פסולה", "שלא", "לשמה", "אף", "מנחת", "קנאות", "פסולה", "שלא", "לשמה"]

def words : List String := paragraph7 ++ paragraph8
abbrev surplusToGifts (iniquityWritten likeSinOffering : Bool) := iniquityWritten && likeSinOffering
abbrev validNotForItsSake (jealousy sinLike : Bool) := !(jealousy && sinLike)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 4 = ["מנחת", "קנאות", "מותרה", "נדבה"]) ∧
    (surplusToGifts true true = true ∧ surplusToGifts false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 41).take 5 = ["מה", "חטאת", "פסולה", "שלא", "לשמה"]) ∧
    (validNotForItsSake true true = false ∧ validNotForItsSake false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.JealousyOfferingLikeASinOffering
