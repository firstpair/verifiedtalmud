import VerifiedTalmud.Catalog
/-! 141a:19–20. The first flag marks rubbing from the inside, the second that the mortar is on a garment. On a garment one may not rub from the outside, only from the inside. The first flag marks a new shoe, the second an old one. One may scrape a new shoe but not an old one, lest a layer be peeled off. Rabbi Abbahu reports it from Rabbi Elazar (ben Pedat) from Rabbi Yannai. -/
namespace Talmud.MudOnAGarmentAndOnAShoe
open Catalog

def paragraph19 : List String := ["מיתיבי", "טיט", "שע\"ג", "מנעלו", "מגררו", "בגב", "סכין", "ושעל", "בגדו", "מגררו", "בצפורן", "ובלבד", "שלא", "יכסכס", "מאי", "לאו", "שלא", "יכסכס", "כלל", "לא", "שלא", "יכסכס", "מבחוץ", "אלא", "מבפנים"]
def paragraph20 : List String := ["א\"ר", "אבהו", "א\"ר", "אלעזר", "אמר", "ר'", "ינאי", "מגררין", "מנעל", "חדש", "אבל", "לא", "ישן"]

def words : List String := paragraph19 ++ paragraph20
abbrev mayRub (inside : Bool) (garment : Bool) : Bool := inside || !garment
abbrev mayScrape (newShoe old : Bool) : Bool := newShoe && !old

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 26).take 1 = ["אבהו"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 28).take 1 = ["אלעזר"]) else
  if p = «rabbi-yannai» then decide ((words.drop 30).take 2 = ["ר'", "ינאי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 11).take 3 = ["ובלבד", "שלא", "יכסכס"]) ∧
    (mayRub i true = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 32).take 6 = ["מגררין", "מנעל", "חדש", "אבל", "לא", "ישן"]) ∧
    (mayScrape true false = true ∧ mayScrape n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.MudOnAGarmentAndOnAShoe
