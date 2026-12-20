import VerifiedTalmud.Catalog
/-! 34a:5, 34a:9. Rabbi Yirmeya asks Rabbi Zeira about a bird that needs inspection. The testing version reported by Rabba bar bar Ḥana in Rabbi Yoḥanan’s name is relevant. If firing completes the tiles, prohibition follows independently of a testing concern. Classify the two permitted heat treatments and exhaust the excluded alternatives of coating with potter’s clay, earth or lime and shearing with scissors. -/
namespace Talmud.TestingTilesAndPreparingMeat
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "אנן", "מפני", "שצריך", "לחסמן", "מתנינן", "לה:"]
def paragraph9 : List String := ["תנו", "רבנן", "מולגין", "את", "הראש", "ואת", "הרגלים", "ומהבהבין", "אותן", "באור", "אבל", "אין", "טופלין", "אותם", "בחרסית", "ולא", "באדמה", "ולא", "בסיד", "ואין", "גוזזין", "אותן", "במספרים"]
def context34ap3 : List String := ["בעא", "מיניה", "ר'", "ירמיה", "מרבי", "זירא", "מהו", "לשחטה", "ביום", "טוב", "מי", "מחזקינן", "רעותא", "ביום", "טוב", "או", "לא"]
def context34ap4 : List String := ["אמר", "ליה", "תנינא", "אין", "מלבנין", "את", "הרעפים", "לצלות", "בהן", "והוינן", "בה", "מאי", "קא", "עביד", "ואמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "הכא", "ברעפים", "חדשים", "עסקינן", "מפני", "שצריך", "לבדקן"]
def context34ap1 : List String := ["שצריך", "לבדקן", "ואמרי", "לה", "מפני", "שצריך", "לחסמן"]
def words : List String := paragraph5 ++ paragraph9

inductive Method where
  | scald | singe | clay | earth | lime | shears
  deriving DecidableEq
def forbidden (testingCounts test harden : Bool) := harden || (testingCounts && test)
def ordinary : Method → Bool
  | .scald | .singe => true
  | _ => false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context34ap3.drop 3).take 1 = ["ירמיה"]) else
  if p = «rav-zera» then decide ((context34ap3.drop 4).take 2 = ["מרבי", "זירא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((context34ap4.drop 15).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context34ap4.drop 20).take 1 = ["יוחנן"]) else
  false

theorem tile (test : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context34ap1.drop 4).take 3 = ["מפני", "שצריך", "לחסמן"] ∧
     (words.drop 2).take 6 = ["אנן", "מפני", "שצריך", "לחסמן", "מתנינן", "לה:"]) ∧
    (forbidden true test true = forbidden false test true ∧ (forbidden true test false ≠ forbidden false test false ↔ test = true)) := by
  refine ⟨by decide, ?_⟩
  cases test <;> decide

theorem methods (m : Method) :
    ((words.drop 10).take 8 = ["מולגין", "את", "הראש", "ואת", "הרגלים", "ומהבהבין", "אותן", "באור"] ∧
     (words.drop 18).take 5 = ["אבל", "אין", "טופלין", "אותם", "בחרסית"]) ∧
    (ordinary m = false ↔ m = .clay ∨ m = .earth ∨ m = .lime ∨ m = .shears) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TestingTilesAndPreparingMeat
