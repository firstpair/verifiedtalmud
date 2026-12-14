import VerifiedTalmud.Catalog
/-! 53b:6. The first flag marks repeating the word, the second that it is Shema or a word of thanksgiving; the repetition suggests two authorities. The first flag marks the same name said twice, the second words between the two mentions; the formula separates them, so they are not adjacent. -/
namespace Talmud.NotRepeatingWordsOfPraise
open Catalog

def words : List String := ["אנו", "ליה", "וליה", "עינינו", "כו':", "איני", "והאמר", "רבי", "זירא", "כל", "האומר", "שמע", "שמע", "כאילו", "אמר", "מודים", "מודים", "אלא", "הכי", "אמרי", "המה", "משתחוים", "קדמה", "ואנו", "ליה", "(אנחנו", "מודים)", "ועינינו", "ליה", "מיחלות:"]

abbrev silenced (repeated praiseWord : Bool) := repeated && praiseWord
abbrev nameAdjacent (sameName separated : Bool) := sameName && !separated

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 7).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (w r : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 9).take 8 = ["כל", "האומר", "שמע", "שמע", "כאילו", "אמר", "מודים", "מודים"]) ∧
    (silenced true true = true ∧ silenced false w = false ∧ silenced r false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 27).take 2 = ["ועינינו", "ליה"]) ∧
    (nameAdjacent true true = false ∧ nameAdjacent true false = true ∧ nameAdjacent false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NotRepeatingWordsOfPraise
