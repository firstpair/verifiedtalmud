import VerifiedTalmud.Catalog
/-! 12b:6–7. The first flag marks an action of a minor, the second mere thought. The dilemma concerns thought alone, which the mishna Rabbi Ami cites says is ineffective. The mishna already teaches that minors have effective action; a minor’s action without mere thought counts. -/
namespace Talmud.MinorsActionAndThought
open Catalog

def paragraph6 : List String := ["א\"ר", "חייא", "בר", "אבא", "בעי", "רבי", "יוחנן", "קטן", "יש", "לו", "מחשבה", "או", "אין", "לו", "מחשבה"]
def paragraph7 : List String := ["א\"ל", "רבי", "אמי", "ותיבעי", "ליה", "מעשה", "מ\"ש", "מעשה", "דלא", "קא", "מבעיא", "ליה", "דתנן", "יש", "להן", "מעשה", "מחשבה", "נמי", "לא", "תיבעי", "ליה", "דתנן", "אין", "להן", "מחשבה"]

def words : List String := paragraph6 ++ paragraph7
abbrev minorCounts (isAction isThought : Bool) : Bool := isAction && !isThought

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rabbi-ammi» then decide ((words.drop 17).take 1 = ["אמי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 7).take 8 = ["קטן", "יש", "לו", "מחשבה", "או", "אין", "לו", "מחשבה"]) ∧
    (minorCounts a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 18).take 3 = ["ותיבעי", "ליה", "מעשה"]) ∧
    (minorCounts true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MinorsActionAndThought
