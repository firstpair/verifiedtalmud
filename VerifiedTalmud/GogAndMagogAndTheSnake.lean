import VerifiedTalmud.Catalog
/-! 13a:2–3. The deliverances are ordered: the exodus from Egypt (1), the subjugation by the kingdoms (2) and the war of Gog and Magog (3). Rav Yosef teaches that the “new thing” is the war of Gog and Magog, before which the former deliverances are not remembered. A man escaped a wolf, then a lion, then a snake; he forgot the first two and told only of the snake, as later troubles make Israel forget earlier ones. -/
namespace Talmud.GogAndMagogAndTheSnake
open Catalog

def paragraph2 : List String := ["הנני", "עושה", "חדשה", "עתה", "תצמח", "תני", "רב", "יוסף", "זו", "מלחמת", "גוג", "ומגוג"]
def paragraph3 : List String := ["משל", "למה", "הדבר", "דומה", "לאדם", "שהיה", "מהלך", "בדרך", "ופגע", "בו", "זאב", "וניצל", "ממנו", "והיה", "מספר", "והולך", "מעשה", "זאב", "פגע", "בו", "ארי", "וניצל", "ממנו", "והיה", "מספר", "והולך", "מעשה", "ארי", "פגע", "בו", "נחש", "וניצל", "ממנו", "שכח", "מעשה", "שניהם", "והיה", "מספר", "והולך", "מעשה", "נחש", "אף", "כך", "ישראל", "צרות", "אחרונות", "משכחות", "את", "הראשונות:"]

def words : List String := paragraph2 ++ paragraph3
abbrev forgotten (earlier later : Nat) : Bool := decide (earlier < later)
abbrev recounted (dangers : List String) : Option String := dangers.getLast?

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 8).take 4 = ["זו", "מלחמת", "גוג", "ומגוג"]) ∧
    (forgotten 1 3 = true ∧ forgotten 2 3 = true ∧ forgotten 3 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 45).take 8 = ["שכח", "מעשה", "שניהם", "והיה", "מספר", "והולך", "מעשה", "נחש"]) ∧
    (recounted ["wolf", "lion", "snake"] = some "snake") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GogAndMagogAndTheSnake
