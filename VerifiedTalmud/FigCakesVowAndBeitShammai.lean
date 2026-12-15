import VerifiedTalmud.Catalog
/-! 9a:1. The flag marks Beit Shammai’s view. They say he is a nazirite; Beit Hillel say he is not. The first flag marks Beit Shammai, the second Rabbi Yehuda’s reading. On it even Beit Shammai meant only one who said the figs are an offering to him, which forbids the figs but makes no nazirite. -/
namespace Talmud.FigCakesVowAndBeitShammai
open Catalog

def words : List String := ["מתני׳", "הריני", "נזיר", "מן", "הגרוגרות", "ומן", "הדבילה", "בש\"א", "נזיר", "ובה\"א", "אינו", "נזיר", "אמר", "רבי", "יהודה", "אף", "כשאמרו", "ב\"ש", "לא", "אמרו", "אלא", "באומר", "הרי", "הן", "עלי", "קרבן:"]

abbrev nazirite (shammai yehudaReading : Bool) : Bool := shammai && !yehudaReading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 5 = ["בש\"א", "נזיר", "ובה\"א", "אינו", "נזיר"]) ∧
    (nazirite s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 7 = ["לא", "אמרו", "אלא", "באומר", "הרי", "הן", "עלי"]) ∧
    (nazirite true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FigCakesVowAndBeitShammai
