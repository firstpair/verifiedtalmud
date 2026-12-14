import VerifiedTalmud.Catalog
/-! 30b:16–17. The flag records the view that a moving enclosure counts as a tent. The baraita records Rabbi declaring impure and Rabbi Yose son of Rabbi Yehuda declaring pure. -/
namespace Talmud.MovingTentDispute
open Catalog

def paragraph16 : List String := ["רבי", "יהודה", "אומר", "אף", "בית", "הקברות:", "תנא", "מפני", "שיכול", "לחוץ", "ולילך", "בשידה", "תיבה", "ומגדל", "קא", "סבר", "אהל", "זרוק", "שמיה", "אהל"]
def paragraph17 : List String := ["ובפלוגתא", "דהני", "תנאי", "דתניא", "הנכנס", "לארץ", "העמים", "בשידה", "תיבה", "ומגדל", "רבי", "מטמא", "רבי", "יוסי", "ברבי", "יהודה", "מטהר"]

def words : List String := paragraph16 ++ paragraph17
abbrev pure (movingTentCounts : Bool) := movingTentCounts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  if p = «rabi» then decide ((words.drop 30).take 2 = ["רבי", "מטמא"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 33).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 14).take 6 = ["קא", "סבר", "אהל", "זרוק", "שמיה", "אהל"]) ∧
    (pure t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 30).take 7 = ["רבי", "מטמא", "רבי", "יוסי", "ברבי", "יהודה", "מטהר"]) ∧
    (pure a ≠ pure b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MovingTentDispute
