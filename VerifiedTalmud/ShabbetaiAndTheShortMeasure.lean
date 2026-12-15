import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 90b:4–5. Model Rabbi Yohanan’s example by subtracting the reserved quantity from supply. The passage gives no numerical law for prices. For the separate practice in the Amos citation, measure the buyer’s deficit against the promised volume in one sale. -/
namespace Talmud.ShabbetaiAndTheShortMeasure
open Catalog

def paragraph4 : List String := ["תנו", "רבנן", "אוצרי", "פירות", "ומלוי", "ברבית", "ומקטיני", "איפה", "ומפקיעי", "שערים", "עליהן", "הכתוב", "אומר", "(עמוס", "ח,", "ה)", "לאמר", "מתי", "יעבור", "החדש", "ונשבירה", "שבר", "והשבת", "ונפתחה", "בר", "להקטין", "איפה", "ולהגדיל", "שקל", "ולעות", "מאזני", "מרמה", "וכתיב", "(עמוס", "ח,", "ז)", "נשבע", "ה'", "בגאון", "יעקב", "אם", "אשכח", "לנצח", "כל", "מעשיהם"]
def paragraph5 : List String := ["אוצרי", "פירות", "כגון", "מאן", "אמר", "ר'", "יוחנן", "כגון", "שבתי", "אצר", "פירות"]

def words : List String := paragraph4 ++ paragraph5
abbrev withheld (supply stock : Nat) := supply - stock
abbrev shortfall (promised actual : Nat) := promised - actual

def inPassage (p : Person) : Bool :=
  if p = «amos» then decide ((words.drop 13).take 1 = ["(עמוס"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 50).take 2 = ["ר'", "יוחנן"]) else
  if p = «shabbetai-the-hoarder» then decide ((words.drop 53).take 3 = ["שבתי", "אצר", "פירות"]) else
  false

theorem textualCase (h n : Nat) :
    (inPassage «amos» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shabbetai-the-hoarder» = true ∧
     (words.drop 2).take 2 = ["אוצרי", "פירות"] ∧
     (words.drop 49).take 7 = ["אמר", "ר'", "יוחנן", "כגון", "שבתי", "אצר", "פירות"]) ∧
    (h ≤ n → withheld n h + h = n ∧ (withheld n h < n ↔ 0 < h)) := by
  refine ⟨by decide, ?_⟩
  unfold withheld
  omega

theorem consequence (p a : Nat) :
    (inPassage «amos» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shabbetai-the-hoarder» = true ∧
     (words.drop 6).take 4 = ["ומקטיני", "איפה", "ומפקיעי", "שערים"] ∧
     (words.drop 25).take 4 = ["להקטין", "איפה", "ולהגדיל", "שקל"]) ∧
    ((0 < shortfall p a ↔ a < p) ∧ shortfall p p = 0) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall
  omega

end Talmud.ShabbetaiAndTheShortMeasure
