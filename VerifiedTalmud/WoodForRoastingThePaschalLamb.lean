import VerifiedTalmud.Catalog
/-! 90a:14–15. The first flag selects Rebbi’s view, the second says the money is for wood to roast the lamb. All agree for wood, since it prepares the offering itself. Rabba is Rabba bar Naḥmani, who is paired with Rabbi Zeira. For other items Rebbi permits and the Rabbis forbid: the answer follows the view chosen. -/
namespace Talmud.WoodForRoastingThePaschalLamb
open Catalog

def paragraph14 : List String := ["רבה", "ורבי", "זירא", "חד", "אמר", "בעצים", "לצלייתו", "כולי", "עלמא", "לא", "פליגי", "דכיון", "דתקנתא", "דפסח", "הוא", "כגופא", "דפסח", "דמי", "כי", "פליגי", "במצה", "ומרור"]
def paragraph15 : List String := ["רבנן", "סברי", "הא", "אכילה", "אחריתי", "היא", "ורבי", "סבר", "כיון", "דהכשירו", "דפסח", "הוא", "כגופא", "דפסח", "דמי"]

def words : List String := paragraph14 ++ paragraph15
abbrev mayUseFunds (rebbi forRoasting : Bool) : Bool := forRoasting || rebbi

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["רבה"]) else
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["ורבי", "זירא"]) else
  if p = «rabi» then decide ((words.drop 28).take 2 = ["ורבי", "סבר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 5).take 6 = ["בעצים", "לצלייתו", "כולי", "עלמא", "לא", "פליגי"]) ∧
    (mayUseFunds r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 28).take 6 = ["ורבי", "סבר", "כיון", "דהכשירו", "דפסח", "הוא"]) ∧
    (mayUseFunds a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WoodForRoastingThePaschalLamb
