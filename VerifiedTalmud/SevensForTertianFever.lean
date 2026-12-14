import VerifiedTalmud.Catalog
/-! 67a:1–2. The list has eight kinds, from thorns to hairs of an old dog, seven of each. The flags record a knife made wholly of iron and a thread tied to the bush. -/
namespace Talmud.SevensForTertianFever
open Catalog

def paragraph1 : List String := ["לאשתא", "תילתא", "לייתי", "שבעה", "סילוי", "משבעה", "דיקלי", "ושבעה", "ציבי", "משבעה", "כשורי", "ושבעה", "סיכי", "משבעה", "גשורי", "ושבעה", "קטימי", "משבעה", "תנורי", "ושבעה", "עפרי", "משבעה", "סנרי", "ושבעה", "כופרי", "משבעה", "ארבי", "ושבעה", "בוני", "כמוני", "ושבעה", "ביני", "מדיקנא", "דכלבא", "סבא", "ולציירינהו", "בחללא", "דבי", "צוארא", "בנירא", "ברקא"]
def paragraph2 : List String := ["א\"ר", "יוחנן", "לאשתא", "צמירתא", "לישקל", "סכינא", "דכולא", "פרזלא", "וליזל", "להיכא", "דאיכא", "וורדינא", "וליקטר", "ביה", "נירא", "ברקא"]

def words : List String := paragraph1 ++ paragraph2
abbrev ready (allIron threadTied : Bool) := allIron && threadTied

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 42).take 1 = ["יוחנן"]) else
  false

theorem textualCase (k t : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["שבעה", "סילוי", "משבעה", "דיקלי"] ∧
     (words.drop 30).take 5 = ["ושבעה", "ביני", "מדיקנא", "דכלבא", "סבא"]) ∧
    (k = 8 → t = 7 * k → t = 56) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (i t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 4 = ["לישקל", "סכינא", "דכולא", "פרזלא"] ∧
     (words.drop 53).take 4 = ["וליקטר", "ביה", "נירא", "ברקא"]) ∧
    (ready i t = true ↔ i = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases t <;> decide

end Talmud.SevensForTertianFever
