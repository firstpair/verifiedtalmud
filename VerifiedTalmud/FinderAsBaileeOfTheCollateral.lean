import VerifiedTalmud.Catalog
/-! 82a:9–10. The flags mark Rav Yosef’s view and theft of the article. An unpaid bailee, as Rabba holds, is not liable for theft; a paid one, as Rav Yosef holds, is. Rabbi Yitzḥak, cited earlier in the span, is not linked because several Sages bear the name. If all accept Rav Yosef’s view, the keeper is liable exactly when the article is stolen. -/
namespace Talmud.FinderAsBaileeOfTheCollateral
open Catalog

def paragraph9 : List String := ["אלא", "משכנו", "שלא", "בשעת", "הלואתו", "כולי", "עלמא", "אית", "להו", "דרבי", "יצחק", "והכא", "במשכנו", "בשעת", "הלואתו", "ובשומר", "אבידה", "קא", "מיפלגי", "דאיתמר", "שומר", "אבידה", "רבה", "אמר", "כשומר", "חנם", "רב", "יוסף", "אמר", "כשומר", "שכר"]
def paragraph10 : List String := ["לימא", "דרב", "יוסף", "תנאי", "היא", "לא", "בשומר", "אבידה", "דכולי", "עלמא", "אית", "להו", "דרב", "יוסף", "והכא"]

def words : List String := paragraph9 ++ paragraph10
abbrev liableForTheft (yosefView stolen : Bool) := yosefView && stolen

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 22).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 26).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 22).take 9 = ["רבה", "אמר", "כשומר", "חנם", "רב", "יוסף", "אמר", "כשומר", "שכר"]) ∧
    (liableForTheft false s = false ∧ liableForTheft true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 39).take 6 = ["דכולי", "עלמא", "אית", "להו", "דרב", "יוסף"]) ∧
    (liableForTheft true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FinderAsBaileeOfTheCollateral
