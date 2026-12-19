import VerifiedTalmud.Catalog
/-! 107b:1–2. The flag says whether jewelry. Given. -/
namespace Talmud.JewelryNotCharity
open Catalog

def paragraph1 : List String := ["צדקה", "מ\"ד", "צדקה", "אבל", "תכשיט", "יהבינן", "לה", "דלא", "ניחא", "ליה", "דתינוול"]
def paragraph2 : List String := ["תא", "שמע", "היבמה", "ג'", "חדשים", "הראשונים", "ניזונת", "משל", "בעלה"]

def words : List String := paragraph1 ++ paragraph2
abbrev given3862 (jewelry : Bool) : Bool := jewelry

theorem textualCase  :
    ((words.drop 0).take 3 = ["צדקה", "מ\"ד", "צדקה"]) ∧
    (given3862 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["אבל", "תכשיט", "יהבינן", "לה"]) ∧
    (given3862 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JewelryNotCharity
