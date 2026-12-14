import VerifiedTalmud.Catalog
/-! 38a:4–5. Five are red and five white. Rav Kahana, who holds the mnemonic, is not linked because of namesakes. Let q be the quarter-logs in one cup. Reading the measure per cup is an assumption. -/
namespace Talmud.TenQuarterMeasures
open Catalog

def paragraph4 : List String := ["א\"ר", "אלעזר", "עשר", "רביעיות", "הן", "ונקיט", "רב", "כהנא", "בידיה", "חמש", "סומקתא", "וחמש", "חיוורתא", "חמש", "סומקתא", "נזיר", "ועושה", "פסח", "שהורו", "במקדש", "ומתו"]
def paragraph5 : List String := ["נזיר", "רביעית", "יין", "לנזיר", "עושה", "פסח", "דאמר", "רב", "יהודה", "אמר", "שמואל", "ארבע", "כוסות", "הללו", "צריך", "שיהא", "בהן", "כדי", "רביעית", "שהורו", "שתה", "רביעית", "יין", "אל", "יורה", "במקדש", "שתה", "רביעית", "יין", "ונכנס", "למקדש", "חייב", "מיתה"]

def words : List String := paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 4 = ["אלעזר", "עשר", "רביעיות", "הן"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 27).take 6 = ["דאמר", "רב", "יהודה", "אמר", "שמואל", "ארבע"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 30).take 4 = ["אמר", "שמואל", "ארבע", "כוסות"]) else
  false

theorem textualCase (r w : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 4 = ["חמש", "סומקתא", "וחמש", "חיוורתא"]) ∧
    (r = 5 → w = 5 → r + w = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (q : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 8 = ["ארבע", "כוסות", "הללו", "צריך", "שיהא", "בהן", "כדי", "רביעית"]) ∧
    (q = 1 → 4 * q = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenQuarterMeasures
