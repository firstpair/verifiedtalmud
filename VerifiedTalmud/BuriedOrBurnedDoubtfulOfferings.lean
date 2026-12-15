import VerifiedTalmud.Catalog
/-! 34a:1–2. The first flag marks Rabbi Yehuda’s view, the second the provisional guilt offering. The first tanna burns it; Rabbi Yehuda buries it. The first flag marks Rabbi Yehuda’s view, the second a wish to be stringent. Rabbi Yehuda permits it; the Sages answer that one may not change. -/
namespace Talmud.BuriedOrBurnedDoubtfulOfferings
open Catalog

def paragraph1 : List String := ["אשם", "תלוי", "ישרף", "רבי", "יהודה", "אומר", "יקבר", "חטאת", "העוף", "הבאה", "על", "הספק", "תשרף", "ר'", "יהודה", "אומר", "יטילנה", "לאמה"]
def paragraph2 : List String := ["כל", "הנקברין", "לא", "ישרפו", "וכל", "הנשרפין", "לא", "יקברו", "ר'", "יהודה", "אומר", "אם", "רצה", "להחמיר", "על", "עצמו", "לשרוף", "את", "הנקברין", "רשאי", "אמרו", "לו", "אינו", "מותר", "לשנות"]

def words : List String := paragraph1 ++ paragraph2
abbrev buried (yehudaView doubtfulGuilt : Bool) : Bool := yehudaView && doubtfulGuilt
abbrev mayBurnBuried (yehudaView stringent : Bool) : Bool := yehudaView && stringent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["אשם", "תלוי", "ישרף"]) ∧
    (buried true true = true ∧ buried false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 38).take 5 = ["אמרו", "לו", "אינו", "מותר", "לשנות"]) ∧
    (mayBurnBuried false s = false ∧ mayBurnBuried true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BuriedOrBurnedDoubtfulOfferings
