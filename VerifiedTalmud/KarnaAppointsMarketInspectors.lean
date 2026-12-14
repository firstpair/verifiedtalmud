import VerifiedTalmud.Catalog
/-! 89a:10–11. Karna taught, as Rami bar Ḥama said in Rabbi Yitzḥak’s name, that inspectors are appointed both for measures and for prices because of cheats. The first flag selects that view; the second marks inspection of prices. The baraita lets the buyer ask for a litra, a half litra or a quarter litra, each weighed with its own weight. Weights are counted here in quarter litras. -/
namespace Talmud.KarnaAppointsMarketInspectors
open Catalog

def paragraph10 : List String := ["נפק", "דרש", "להו", "מעמידין", "אגרדמין", "בין", "למדות", "בין", "לשערים", "א\"ל", "מה", "שמך", "קרנא", "תיפוק", "ליה", "קרנא", "בעיניה", "נפקא", "ליה", "קרנא", "בעיניה", "ואיהו", "כמאן", "סבר", "כי", "הא", "דאמר", "רמי", "בר", "חמא", "א\"ר", "יצחק", "מעמידין", "אגרדמין", "בין", "למדות", "בין", "לשערים", "מפני", "הרמאין"]
def paragraph11 : List String := ["ת\"ר", "היה", "מבקש", "ממנו", "ליטרא", "שוקל", "לו", "ליטרא", "חצי", "ליטרא", "שוקל", "לו", "חצי", "ליטרא", "רביע", "ליטרא", "שוקל", "לו", "רביע", "ליטרא", "מאי", "קמ\"ל", "דמתקנינן", "מתקלי", "עד", "הכי"]

def words : List String := paragraph10 ++ paragraph11
abbrev appointFor (bothView forPrices : Bool) := bothView || !forPrices
abbrev quarters (litra half quarter : Nat) : Nat := 4 * litra + 2 * half + quarter

def inPassage (p : Person) : Bool :=
  if p = «karna» then decide ((words.drop 12).take 1 = ["קרנא"]) else
  if p = «rami-b-hama» then decide ((words.drop 27).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «karna» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 38).take 2 = ["מפני", "הרמאין"]) ∧
    (appointFor true p = true ∧ appointFor false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (n : Nat) :
    (inPassage «karna» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 54).take 6 = ["רביע", "ליטרא", "שוקל", "לו", "רביע", "ליטרא"]) ∧
    (quarters 1 0 0 = 4 ∧ quarters 0 1 0 = 2 ∧ quarters 0 0 n = n) := by
  refine ⟨by decide, ?_⟩
  unfold quarters
  omega

end Talmud.KarnaAppointsMarketInspectors
