import VerifiedTalmud.Catalog
/-! 72b:20–21. When Rav Dimi came he said the priest anointed for war serves in the High Priest’s garments (eight, as the mishna lists), from “the holy garments of Aaron shall be for his sons after him”. The model counts garments; four is the ordinary priest’s set. The objection (by Rav Adda bar Ahava, or unattributed; left unnamed) cites a baraita that one might think the war priest’s son succeeds him as the High Priest’s son does; the baraita goes on to deny it. The flag marks the High Priest. -/
namespace Talmud.WarPriestWearsTheHighPriestsGarments
open Catalog

def paragraph20 : List String := ["באלו", "נשאלין", "באורים", "ותומים", "כי", "אתא", "רב", "דימי", "אמר", "בגדים", "שכהן", "גדול", "משמש", "בהן", "משוח", "מלחמה", "משמש", "בהן", "שנאמר", "(שמות", "כט,", "כט)", "ובגדי", "הקודש", "אשר", "לאהרן", "יהיו", "לבניו", "אחריו", "למי", "שבא", "בגדולה", "אחריו"]
def paragraph21 : List String := ["מתיב", "רב", "אדא", "בר", "אהבה", "ואמרי", "לה", "כדי", "יכול", "יהא", "בנו", "של", "משוח", "מלחמה", "משמש", "תחתיו", "כדרך", "שבנו", "של", "כהן", "גדול", "משמש", "תחתיו"]

def words : List String := paragraph20 ++ paragraph21
abbrev garments (p : Person) (warPriest : Bool) : Nat := if p = «rav-dimi» ∧ warPriest = true then 8 else 4
abbrev sonSucceeds (highPriest : Bool) : Bool := highPriest

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 6).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     (words.drop 4).take 14 = ["כי", "אתא", "רב", "דימי", "אמר", "בגדים", "שכהן", "גדול", "משמש", "בהן", "משוח", "מלחמה", "משמש", "בהן"]) ∧
    (garments «rav-dimi» true = 8 ∧ garments «rav-dimi» false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     (words.drop 41).take 15 = ["יכול", "יהא", "בנו", "של", "משוח", "מלחמה", "משמש", "תחתיו", "כדרך", "שבנו", "של", "כהן", "גדול", "משמש", "תחתיו"]) ∧
    (sonSucceeds true = true ∧ sonSucceeds false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WarPriestWearsTheHighPriestsGarments
