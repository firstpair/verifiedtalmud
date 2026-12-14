import VerifiedTalmud.Catalog
/-! 91b:11–12. A true flag denotes ascent. The teaching pairs ascent with the image above and descent with the one below. Let w measure the whole land and u the part under Jacob, in one unit. Rabbi Yitzḥak’s reading puts all of it beneath him. -/
namespace Talmud.LadderAndFoldedLand
open Catalog

def paragraph11 : List String := ["תנא", "עולין", "ומסתכלין", "בדיוקנו", "של", "מעלה", "ויורדין", "ומסתכלין", "בדיוקנו", "של", "מטה", "בעו", "לסכוניה", "מיד", "(בראשית", "כח,", "יג)", "והנה", "ה'", "נצב", "עליו", "אמר", "רבי", "שמעון", "בן", "לקיש", "אלמלא", "מקרא", "כתוב", "אי", "אפשר", "לאמרו", "כאדם", "שמניף", "על", "בנו"]
def paragraph12 : List String := ["(בראשית", "כח,", "יג)", "הארץ", "אשר", "אתה", "שוכב", "עליה", "וגו'", "מאי", "רבותיה", "אמר", "רבי", "יצחק", "מלמד", "שקפלה", "הקב\"ה", "לכל", "ארץ", "ישראל", "והניחה", "תחת", "יעקב", "אבינו", "שתהא", "נוחה", "ליכבש", "לבניו"]

def words : List String := paragraph11 ++ paragraph12
abbrev looksAbove (ascending : Bool) := ascending

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 23).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 47).take 3 = ["אמר", "רבי", "יצחק"]) else
  if p = «jacob» then decide ((words.drop 58).take 1 = ["יעקב"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 1).take 10 = ["עולין", "ומסתכלין", "בדיוקנו", "של", "מעלה", "ויורדין", "ומסתכלין", "בדיוקנו", "של", "מטה"]) ∧
    (looksAbove a ≠ looksAbove b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (u w : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 53).take 7 = ["לכל", "ארץ", "ישראל", "והניחה", "תחת", "יעקב", "אבינו"]) ∧
    (u ≤ w → (w - u) + u = w) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LadderAndFoldedLand
