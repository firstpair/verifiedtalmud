import VerifiedTalmud.Catalog
/-! 62b:10–11. Use a field of four equal units of size q. The seller owns half. The first wording transfers that whole share, the second half of it. Abaye withdraws the inference from silence. Compare the two amounts on a nonempty field. -/
namespace Talmud.HalfMyLandAndMyHalfOfTheLand
open Catalog

def paragraph10 : List String := ["אמר", "רבה", "פלגא", "דאית", "לי", "בארעא", "פלגא", "פלגא", "בארעא", "דאית", "לי", "ריבעא", "א\"ל", "אביי", "מאי", "שנא", "הכי", "ומ\"ש", "הכי", "אישתיק"]
def paragraph11 : List String := ["אמר", "אביי", "אנא", "סברי", "מדאישתיק", "קבולי", "קבלה", "ולא", "היא", "חזינא", "הנהו", "שטרי", "דנפקי", "מבי", "מר", "וכתיב", "בהו", "הכי", "פלגא", "דאית", "לי", "בארעא", "פלגא", "פלגא", "בארעא", "דאית", "לי", "ריבעא"]

def words : List String := paragraph10 ++ paragraph11
abbrev sale (wholeShare : Bool) (quarter : Nat) := if wholeShare then 2 * quarter else quarter

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 13).take 1 = ["אביי"]) else
  false

theorem textualCase (q : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 12 = ["אמר", "רבה", "פלגא", "דאית", "לי", "בארעא", "פלגא", "פלגא", "בארעא", "דאית", "לי", "ריבעא"]) ∧
    (sale true q + sale true q = 4*q ∧ 2 * sale false q = sale true q) := by
  refine ⟨by decide, ?_⟩
  simp [sale]; omega

theorem consequence (q : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 20).take 9 = ["אמר", "אביי", "אנא", "סברי", "מדאישתיק", "קבולי", "קבלה", "ולא", "היא"] ∧
     (words.drop 35).take 13 = ["וכתיב", "בהו", "הכי", "פלגא", "דאית", "לי", "בארעא", "פלגא", "פלגא", "בארעא", "דאית", "לי", "ריבעא"]) ∧
    (0 < q → sale false q < sale true q) := by
  refine ⟨by decide, ?_⟩
  simp [sale]; omega

end Talmud.HalfMyLandAndMyHalfOfTheLand
