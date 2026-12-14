import VerifiedTalmud.Catalog
/-! 40b:5–6. The second flag is false for Rabbi Yoḥanan, who uses the verse of sale for Rabbi Yosei bar Ḥanina’s lesson and so allows redemption as well as purchase. The second flag is true for Rabbi Elazar: only purchase. He uses the verse of holiness for the rule that the produce takes hold of its price. -/
namespace Talmud.SeventhYearByPurchaseOnly
open Catalog

def paragraph5 : List String := ["ורבי", "יוחנן", "האי", "כי", "תמכרו", "ממכר", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדר'", "יוסי", "בר", "חנינא", "דתניא", "א\"ר", "יוסי", "בר", "חנינא", "בוא", "וראה", "כמה", "קשה", "אבקה", "של", "שביעית", "וכו'", "אדם", "נושא", "ונותן", "בפירות", "שביעית", "לסוף", "מוכר", "את", "מטלטליו", "ואת", "כליו", "שנאמר", "בשנת", "היובל", "הזאת", "תשובו", "איש", "אל", "אחוזתו", "וסמיך", "ליה", "וכי", "תמכרו", "ממכר", "לעמיתך", "וגו'"]
def paragraph6 : List String := ["ור'", "אלעזר", "האי", "קרא", "דר'", "יוחנן", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדתניא", "(ויקרא", "כה,", "יב)", "כי", "יובל", "היא", "קדש", "מה", "קדש", "תופס", "את", "דמיו", "אף", "שביעית", "תופסת", "את", "דמיה"]

def words : List String := paragraph5 ++ paragraph6
abbrev transfers (byPurchase purchaseOnly : Bool) := byPurchase || !purchaseOnly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ורבי", "יוחנן"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 12).take 3 = ["יוסי", "בר", "חנינא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 55).take 3 = ["אלעזר", "האי", "קרא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 22).take 5 = ["כמה", "קשה", "אבקה", "של", "שביעית"]) ∧
    (transfers p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 73).take 10 = ["מה", "קדש", "תופס", "את", "דמיו", "אף", "שביעית", "תופסת", "את", "דמיה"]) ∧
    (transfers p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SeventhYearByPurchaseOnly
