import VerifiedTalmud.Catalog
/-! 11a:2–3. The first flag marks a covering with a roof, the second a height of ten handbreadths. In this version the lack of a roof suffices even at that height. The baraita that says he has not fulfilled his duty is read of netting that has a roof. -/
namespace Talmud.NettedCanopyWithoutRoof
open Catalog

def paragraph2 : List String := ["ל\"א", "אמרי", "לה", "אמר", "רב", "יהודה", "אמר", "שמואל", "מותר", "לישן", "בכילת", "חתנים", "בסוכה", "לפי", "שאין", "לה", "גג", "אע\"פ", "שגבוהה", "עשרה"]
def paragraph3 : List String := ["מיתיבי", "הישן", "בכילה", "בסוכה", "לא", "יצא", "ידי", "חובתו", "הכא", "במאי", "עסקינן", "בשיש", "לה", "גג"]

def words : List String := paragraph2 ++ paragraph3
abbrev fulfils (hasRoof tenHigh : Bool) := !hasRoof

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 3 = ["אמר", "שמואל", "מותר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 4 = ["לפי", "שאין", "לה", "גג"]) ∧
    (fulfils false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 6 = ["הכא", "במאי", "עסקינן", "בשיש", "לה", "גג"]) ∧
    (fulfils r t = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

end Talmud.NettedCanopyWithoutRoof
