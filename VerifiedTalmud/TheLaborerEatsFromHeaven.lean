import VerifiedTalmud.Catalog
/-! 93a:2–3. Rabbi Yoḥanan, who holds the master may say “work for me and I will not feed you”, follows the baraita. Under the conclusion that the laborer eats from Heaven, the master cannot stipulate. The flags mark that the master provides food and that the worker eats from Heaven’s property. Since all agree the worker eats from Heaven, no stipulation is possible; Rabbi Hoshaya’s “stipulates” means feeding beforehand. -/
namespace Talmud.TheLaborerEatsFromHeaven
open Catalog

def paragraph2 : List String := ["אלא", "אידי", "ואידי", "בשאין", "מעלה", "להן", "מזונות", "ובהא", "פליגי", "דמר", "סבר", "יכול", "ומר", "סבר", "אין", "יכול", "ורבי", "יוחנן", "דאמר", "יכול", "הרב", "שביק", "מתניתין", "ועביד", "כברייתא"]
def paragraph3 : List String := ["אלא", "דכולי", "עלמא", "משל", "שמים", "הוא", "אוכל", "ולא", "מצי", "קציץ", "ומאי", "קוצץ", "דאמר", "רבי", "הושעיא", "מזונות"]

def words : List String := paragraph2 ++ paragraph3
abbrev canStipulate (providesFood heavenly : Bool) : Bool := providesFood && !heavenly
abbrev ruler : Person := «rabbi-yochanan-b-napacha»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 2 = ["ורבי", "יוחנן"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 39).take 1 = ["הושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 16).take 9 = ["ורבי", "יוחנן", "דאמר", "יכול", "הרב", "שביק", "מתניתין", "ועביד", "כברייתא"]) ∧
    (ruler = «rabbi-yochanan-b-napacha» ∧ canStipulate true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 25).take 7 = ["אלא", "דכולי", "עלמא", "משל", "שמים", "הוא", "אוכל"]) ∧
    (canStipulate f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheLaborerEatsFromHeaven
