import VerifiedTalmud.Catalog
/-! 2b:4. In the repeated citation of Rabbi Yehuda, the second expression immediately follows the three words of the first. The inference follows both three-word phrases. The offsets check the cited wording rather than determining the meaning of the word independently. -/
namespace Talmud.JudahEveningAndMorning
open Catalog

def words : List String := ["מיתיבי", "ר'", "יהודה", "אומר", "בודקין", "אור", "(לארבעה)", "עשר", "ובארבעה", "עשר", "שחרית", "ובשעת", "הביעור", "מדקאמר", "רבי", "יהודה", "בודקין", "אור", "ארבעה", "עשר", "ובארבעה", "עשר", "שחרית", "אלמא", "אור", "אורתא", "הוא", "ש\"מ"]

def eveningIndex : Nat := 17
def morningIndex : Nat := 20
def conclusion : Nat := 23

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 10 = ["מדקאמר", "רבי", "יהודה", "בודקין", "אור", "ארבעה", "עשר", "ובארבעה", "עשר", "שחרית"]) ∧
    (morningIndex = eveningIndex + 3) := by
  refine ⟨by decide, ?_⟩
  unfold morningIndex eveningIndex
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 5 = ["אלמא", "אור", "אורתא", "הוא", "ש\"מ"]) ∧
    (conclusion = eveningIndex + 6) := by
  refine ⟨by decide, ?_⟩
  unfold conclusion eveningIndex
  decide

end Talmud.JudahEveningAndMorning
