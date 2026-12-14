import VerifiedTalmud.Catalog
/-! 5a:8. The first flag marks a human seller, the second the sale. The statement is attributed to Rabbi Zeira or Rabbi Ḥanina bar Pappa; both are named. The first flag marks the Holy One, the second the gift. -/
namespace Talmud.SellerSadGiverGlad
open Catalog

def words : List String := ["אמר", "רבי", "זירא", "ואיתימא", "רבי", "חנינא", "בר", "פפא", "בא", "וראה", "שלא", "כמדת", "הקב\"ה", "מדת", "בשר", "ודם", "מדת", "בשר", "ודם", "אדם", "מוכר", "חפץ", "לחבירו", "מוכר", "עצב", "ולוקח", "שמח", "אבל", "הקב\"ה", "אינו", "כן", "נתן", "להם", "תורה", "לישראל", "ושמח", "שנא'", "כי", "לקח", "טוב", "נתתי", "לכם", "תורתי", "אל", "תעזובו."]

abbrev sellerSad (human sold : Bool) := human && sold
abbrev giverGlad (holyOne gave : Bool) := holyOne && gave

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 3 = ["רבי", "זירא", "ואיתימא"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 4).take 4 = ["רבי", "חנינא", "בר", "פפא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 23).take 4 = ["מוכר", "עצב", "ולוקח", "שמח"]) ∧
    (sellerSad true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 31).take 5 = ["נתן", "להם", "תורה", "לישראל", "ושמח"]) ∧
    (giverGlad true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SellerSadGiverGlad
