import VerifiedTalmud.Catalog
/-! 155b:2–3. The flags record reaching twenty without two hairs and the appearance of the signs of a eunuch. The majority of years is taken against a span of seventy, an assumption of the note and not a figure in the paragraph. -/
namespace Talmud.EunuchSignsMajority
open Catalog

def paragraph2 : List String := ["לאו", "איתמר", "עלה", "אמר", "ר'", "שמואל", "בר", "רב", "יצחק", "אמר", "רב", "והוא", "שנולדו", "בו", "סימני", "סריס", "אמר", "רבא", "דיקא", "נמי", "דקתני", "והוא", "הסריס", "שמע", "מינה"]
def paragraph3 : List String := ["וכי", "לא", "נולדו", "לו", "סימני", "סריס", "עד", "כמה", "תני", "ר'", "חייא", "עד", "רוב", "שנותיו", "כי", "אתא", "לקמיה", "דרבי", "חייא", "אי", "כחיש", "אמר", "להו", "ליברי", "ואי", "אברי", "אמר", "להו", "ליכחוש", "דהני", "סימני", "זמנין", "דאתו", "מחמת", "כחישותא", "זמנין", "דאתו", "מחמת", "בריותא"]

def words : List String := paragraph2 ++ paragraph3
abbrev eunuchAt (twenty signs : Bool) := twenty && signs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 5).take 4 = ["שמואל", "בר", "רב", "יצחק"]) else
  if p = «rav» then decide ((words.drop 9).take 2 = ["אמר", "רב"]) else
  if p = «rava» then decide ((words.drop 17).take 1 = ["רבא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 35).take 1 = ["חייא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 11).take 5 = ["והוא", "שנולדו", "בו", "סימני", "סריס"]) ∧
    (eunuchAt true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (y : Nat) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 36).take 3 = ["עד", "רוב", "שנותיו"]) ∧
    (y = 36 → 70 < 2*y) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EunuchSignsMajority
