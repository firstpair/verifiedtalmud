import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7a:13–14. The second flag adopts the view that consecration of a limb spreads to the whole animal. The first flag marks a part on which life depends. Mar Zutra son of Rav Mari applies the comparison to betrothal of half a woman. -/
namespace Talmud.BetrothalSpreadsToWhole
open Catalog

def paragraph13 : List String := ["אמר", "ליה", "מר", "זוטרא", "בריה", "דרב", "מרי", "לרבינא", "וניפשטו", "לה", "קידושי", "בכולה", "מי", "לא", "תניא", "האומר", "רגלה", "של", "זו", "עולה", "תהא", "כולה", "עולה"]
def paragraph14 : List String := ["ואפי'", "למ\"ד", "אין", "כולה", "עולה", "ה\"מ", "היכא", "דמקדיש", "דבר", "שאין", "הנשמה", "תלויה", "בו", "אבל", "מקדיש", "דבר", "שהנשמה", "תלויה", "בו", "הויא", "כולה", "עולה"]

def words : List String := paragraph13 ++ paragraph14
abbrev whole (vital spreads : Bool) := spreads || vital

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-mari» then decide ((words.drop 2).take 5 = ["מר", "זוטרא", "בריה", "דרב", "מרי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 15).take 8 = ["האומר", "רגלה", "של", "זו", "עולה", "תהא", "כולה", "עולה"]) ∧
    (whole v true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 37).take 8 = ["מקדיש", "דבר", "שהנשמה", "תלויה", "בו", "הויא", "כולה", "עולה"]) ∧
    (whole v false = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BetrothalSpreadsToWhole
