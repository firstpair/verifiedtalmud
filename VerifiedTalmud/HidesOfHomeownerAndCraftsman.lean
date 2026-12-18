import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 49a:13–14. Rabbi Yonatan ben Akhinai sits with Rabbi Yonatan ben Elazar and Rabbi Ḥanina bar Ḥama. Ben Elazar argues that a homeowner’s hides may be moved and a craftsman’s may not, because the craftsman is particular about them. The flag marks a craftsman. Rabbi Ḥanina bar Ḥama reports in the name of Rabbi Yishmael son of Rabbi Yosei. -/
namespace Talmud.HidesOfHomeownerAndCraftsman
open Catalog

def paragraph13 : List String := ["גמ׳", "יתיב", "ר'", "יונתן", "בן", "עכינאי", "ורבי", "יונתן", "בן", "אלעזר", "ויתיב", "ר'", "חנינא", "בר", "חמא", "גבייהו", "וקא", "מיבעיא", "להו", "שלחין", "של", "בעה\"ב", "תנן", "אבל", "של", "אומן", "כיון", "דקפיד", "עלייהו", "לא", "מטלטלינן", "להו", "או", "דילמא", "של", "אומן", "תנן", "וכ\"ש", "של", "בעה\"ב"]
def paragraph14 : List String := ["אמר", "להו", "ר'", "יונתן", "בן", "אלעזר", "מסתברא", "של", "בעה\"ב", "תנן", "אבל", "של", "אומן", "קפיד", "עלייהו", "אמר", "להו", "ר'", "חנינא", "בר", "חמא", "כך", "אמר", "ר'", "ישמעאל", "בר'", "יוסי"]

def words : List String := paragraph13 ++ paragraph14
abbrev movable (p : Person) (craftsman : Bool) : Bool := if p = «rabbi-yonatan-b-elazar» then !craftsman else true
abbrev reports (p q : Person) : Bool := decide (p = «rabbi-chanina-b-chama») && decide (q = «rabbi-yishmael-b-yose»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan-b-elazar» then decide ((words.drop 6).take 4 = ["ורבי", "יונתן", "בן", "אלעזר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 11).take 4 = ["ר'", "חנינא", "בר", "חמא"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 63).take 4 = ["ר'", "ישמעאל", "בר'", "יוסי"]) else
  if p = «rabbi-yonatan-b-akhinai» then decide ((words.drop 2).take 4 = ["ר'", "יונתן", "בן", "עכינאי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yonatan-b-akhinai» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 46).take 9 = ["מסתברא", "של", "בעה\"ב", "תנן", "אבל", "של", "אומן", "קפיד", "עלייהו"]) ∧
    (movable «rabbi-yonatan-b-elazar» c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yonatan-b-elazar» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 55).take 12 = ["אמר", "להו", "ר'", "חנינא", "בר", "חמא", "כך", "אמר", "ר'", "ישמעאל", "בר'", "יוסי"]) ∧
    (reports «rabbi-chanina-b-chama» «rabbi-yishmael-b-yose» = true ∧ reports «rabbi-yishmael-b-yose» «rabbi-chanina-b-chama» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HidesOfHomeownerAndCraftsman
