import VerifiedTalmud.Catalog
/-! 78b:4–5. The flag marks a red appearance that would pale. Rabbi Yehuda views the wine as red wine; if it would pale, the immersion is valid. If the red appearance would not pale, it is invalid. -/
namespace Talmud.YehudaViewsItAsRedWine
open Catalog

def paragraph4 : List String := ["ועוד", "תניא", "ר'", "יהודה", "אומר", "רואין", "אותו", "כאילו", "הוא", "יין", "אדום", "אם", "דיהה", "מראהו", "כשר"]
def paragraph5 : List String := ["ואם", "לאו", "פסול"]

def words : List String := paragraph4 ++ paragraph5
abbrev fit (paleAsRedWine whiteWine : Bool) : Bool := paleAsRedWine

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 10 = ["רואין", "אותו", "כאילו", "הוא", "יין", "אדום", "אם", "דיהה", "מראהו", "כשר"]) ∧
    (fit true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 3 = ["ואם", "לאו", "פסול"]) ∧
    (fit false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudaViewsItAsRedWine
