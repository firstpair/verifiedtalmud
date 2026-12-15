import VerifiedTalmud.Catalog
/-! 67b:17–18. The first flag marks a poor man who sees the giver, the second coins tossed behind the giver’s back. Tossed behind, the poor are not shamed. Four dinars every Shabbat eve. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.CoinsTossedBehindAndFourDinars
open Catalog

def paragraph17 : List String := ["רבי", "אבא", "הוה", "צייר", "זוזי", "בסודריה", "ושדי", "ליה", "לאחוריה", "וממצי", "נפשיה", "לבי", "עניי", "ומצלי", "עיניה", "מרמאי"]
def paragraph18 : List String := ["רבי", "חנינא", "הוה", "ההוא", "עניא", "דהוה", "רגיל", "לשדורי", "ליה", "ארבעה", "זוזי", "כל", "מעלי", "שבתא", "יומא", "חד", "שדרינהו", "ניהליה", "ביד", "דביתהו", "אתאי", "אמרה", "ליה", "לא", "צריך", "מאי", "חזית", "שמעי", "דהוה", "קאמרי", "ליה", "במה", "אתה", "סועד"]

def words : List String := paragraph17 ++ paragraph18
abbrev embarrassed (seesGiver tossedBehind : Bool) : Bool := seesGiver && !tossedBehind
abbrev given (weeks : Nat) : Nat := 4 * weeks

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 2 = ["רבי", "אבא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 16).take 2 = ["רבי", "חנינא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 2).take 7 = ["הוה", "צייר", "זוזי", "בסודריה", "ושדי", "ליה", "לאחוריה"]) ∧
    (embarrassed s true = false ∧ embarrassed true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 25).take 5 = ["ארבעה", "זוזי", "כל", "מעלי", "שבתא"]) ∧
    (given n = 4 * n) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.CoinsTossedBehindAndFourDinars
