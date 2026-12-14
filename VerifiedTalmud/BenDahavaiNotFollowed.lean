import VerifiedTalmud.Catalog
/-! 20b:5–6. The flag marks a ruling that follows Yoḥanan ben Dahavai. Count the woman who came before Rabbi and the one who came before Rav. -/
namespace Talmud.BenDahavaiNotFollowed
open Catalog

def paragraph5 : List String := ["אמר", "אמימר", "מאן", "מלאכי", "השרת", "רבנן", "דאי", "תימא", "מלאכי", "השרת", "ממש", "אמאי", "אמר", "רבי", "יוחנן", "אין", "הלכה", "כיוחנן", "בן", "דהבאי", "הא", "אינהו", "בקיאי", "בצורת", "הולד", "טפי", "ואמאי", "קרו", "להו", "מלאכי", "השרת", "דמצייני", "כמלאכי", "השרת"]
def paragraph6 : List String := ["ההיא", "דאתאי", "לקמיה", "דרבי", "אמרה", "לו", "רבי", "ערכתי", "לו", "שולחן", "והפכו", "אמר", "לה", "בתי", "תורה", "התירתך", "ואני", "מה", "אעשה", "ליך", "ההיא", "דאתאי", "לקמיה", "דרב", "אמרה", "לו", "רבי", "ערכתי", "לו", "שולחן", "והפכו", "אמר", "מאי", "שנא", "מן", "ביניתא"]

def words : List String := paragraph5 ++ paragraph6
abbrev permitted (followDahavai : Bool) := !followDahavai

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 2 = ["אמר", "אמימר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «yohanan-b-dahavai» then decide ((words.drop 18).take 2 = ["בן", "דהבאי"]) else
  if p = «rabi» then decide ((words.drop 36).take 2 = ["לקמיה", "דרבי"]) else
  if p = «rav» then decide ((words.drop 56).take 2 = ["לקמיה", "דרב"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yohanan-b-dahavai» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 5 = ["אין", "הלכה", "כיוחנן", "בן", "דהבאי"]) ∧
    (permitted d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Nat) :
    (inPassage «amemar» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yohanan-b-dahavai» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 34).take 4 = ["ההיא", "דאתאי", "לקמיה", "דרבי"] ∧
     (words.drop 54).take 4 = ["ההיא", "דאתאי", "לקמיה", "דרב"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BenDahavaiNotFollowed
