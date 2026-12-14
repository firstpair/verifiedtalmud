import VerifiedTalmud.Catalog
/-! 51a:16. Rabbi Zeira in the name of Rabbi Abbahu, or a baraita, lists ten: rinsing and washing, undiluted, full, adorning and wrapping, taking it in both hands, placing it in the right, lifting it a handbreadth and looking at it. The addition of “some say” (sending it to the household) is not counted. He lifts it a handbreadth from the surface; the number counts handbreadths. -/
namespace Talmud.TenThingsOfTheCupOfBlessing
open Catalog

def words : List String := ["א\"ר", "זירא", "א\"ר", "אבהו", "ואמרי", "לה", "במתניתא", "תנא", "עשרה", "דברים", "נאמרו", "בכוס", "של", "ברכה", "טעון", "הדחה", "ושטיפה", "חי", "ומלא", "עיטור", "ועיטוף", "נוטלו", "בשתי", "ידיו", "ונותנו", "בימין", "ומגביהו", "מן", "הקרקע", "טפח", "ונותן", "עיניו", "בו", "ויש", "אומרים", "אף", "משגרו", "במתנה", "לאנשי", "ביתו"]

abbrev cupRules : List String := ["rinsing", "washing", "undiluted", "full", "adorning", "wrapping", "both hands", "right hand", "lifted a handbreadth", "eyes on it"]
abbrev raisedEnough (handbreadths : Nat) : Bool := decide (handbreadths ≥ 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["א\"ר", "זירא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 2).take 2 = ["א\"ר", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 8).take 6 = ["עשרה", "דברים", "נאמרו", "בכוס", "של", "ברכה"]) ∧
    (cupRules.length = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 26).take 4 = ["ומגביהו", "מן", "הקרקע", "טפח"]) ∧
    (raisedEnough 1 = true ∧ raisedEnough 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenThingsOfTheCupOfBlessing
