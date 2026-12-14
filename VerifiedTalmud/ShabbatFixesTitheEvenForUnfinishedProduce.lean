import VerifiedTalmud.Catalog
/-! 34b:3–4. The first flag says the fixing occasion is Shabbat, the second that the produce’s processing is complete. Because Shabbat is called a delight, it would fix the tithing obligation even for unfinished produce; this is what Rav Naḥman rules. With the occasion a courtyard rather than Shabbat, only produce whose processing is complete is fixed. Rav Naḥman answers Rava’s comparison with a received tradition. -/
namespace Talmud.ShabbatFixesTitheEvenForUnfinishedProduce
open Catalog

def paragraph3 : List String := ["בעא", "מניה", "רבא", "מרב", "נחמן", "שבת", "מהו", "שתקבע", "מוקצה", "למעשר", "בדבר", "שלא", "נגמרה", "מלאכתו", "מי", "אמרינן", "כיון", "דכתיב", "(ישעיהו", "נח,", "יג)", "וקראת", "לשבת", "עונג", "קבעה", "ואפילו", "בדבר", "שלא", "נגמרה", "מלאכתו", "או", "דלמא", "בדבר", "שנגמרה", "מלאכתו", "קבעה", "בדבר", "שלא", "נגמרה", "מלאכתו", "לא", "קבעה"]
def paragraph4 : List String := ["א\"ל", "שבת", "קובעת", "בין", "בדבר", "שנגמרה", "מלאכתו", "בין", "בדבר", "שלא", "נגמרה", "מלאכתו", "א\"ל", "ואימא", "שבת", "דומיא", "דחצר", "מה", "חצר", "אינה", "קובעת", "אלא", "בדבר", "שנגמרה", "מלאכתו", "אף", "שבת", "לא", "תקבע", "אלא", "בדבר", "שנגמרה", "מלאכתו", "א\"ל", "לימוד", "ערוך", "הוא", "בידינו", "שהשבת", "קובעת", "בין", "בדבר", "שנגמרה", "מלאכתו", "בין", "בדבר", "שלא", "נגמרה", "מלאכתו"]

def words : List String := paragraph3 ++ paragraph4
abbrev fixesTithe (isShabbat workComplete : Bool) := isShabbat || workComplete

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["בעא", "מניה", "רבא", "מרב"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 4 = ["מניה", "רבא", "מרב", "נחמן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 9 = ["וקראת", "לשבת", "עונג", "קבעה", "ואפילו", "בדבר", "שלא", "נגמרה", "מלאכתו"]) ∧
    (fixesTithe true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 59).take 8 = ["מה", "חצר", "אינה", "קובעת", "אלא", "בדבר", "שנגמרה", "מלאכתו"]) ∧
    (fixesTithe false c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ShabbatFixesTitheEvenForUnfinishedProduce
