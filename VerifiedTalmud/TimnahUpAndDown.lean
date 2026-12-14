import VerifiedTalmud.Catalog
/-! 10a:16–18. A true flag marks the traveller who was disgraced there, Samson, as against Judah, who was elevated. Count towns named Timnah in each answer. Rav Pappa explains the two verbs by the direction of approach. -/
namespace Talmud.TimnahUpAndDown
open Catalog

def paragraph16 : List String := ["כתיב", "(שופטים", "יד,", "א)", "וירד", "שמשון", "תמנתה", "וכתיב", "(בראשית", "לח,", "יג)", "הנה", "חמיך", "עולה", "תמנתה", "א\"ר", "אלעזר", "שמשון", "שנתגנה", "בה", "כתיב", "ביה", "ירידה", "יהודה", "שנתעלה", "בה", "כתיב", "ביה", "עליה"]
def paragraph17 : List String := ["ר'", "שמואל", "בר", "נחמני", "אמר", "שתי", "תמנאות", "היו", "חדא", "בירידה", "וחדא", "בעליה"]
def paragraph18 : List String := ["רב", "פפא", "אמר", "חדא", "תמנה", "הואי", "דאתי", "מהאי", "גיסא", "ירידה", "ודאתי", "מהאי", "גיסא", "עליה", "כגון", "ורדוניא", "ובי", "בארי", "ושוקא", "דנרש"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev descent (disgraced : Bool) := disgraced

def inPassage (p : Person) : Bool :=
  if p = «samson» then decide ((words.drop 5).take 1 = ["שמשון"]) else
  if p = «judah» then decide ((words.drop 23).take 1 = ["יהודה"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 30).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rav-pappa» then decide ((words.drop 42).take 1 = ["פפא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «samson» = true ∧
     inPassage «judah» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 17).take 12 = ["שמשון", "שנתגנה", "בה", "כתיב", "ביה", "ירידה", "יהודה", "שנתעלה", "בה", "כתיב", "ביה", "עליה"]) ∧
    (descent a ≠ descent b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Nat) :
    (inPassage «samson» = true ∧
     inPassage «judah» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 34).take 3 = ["שתי", "תמנאות", "היו"] ∧
     (words.drop 44).take 3 = ["חדא", "תמנה", "הואי"]) ∧
    (a = 2 → b = 1 → a ≠ b ∧ a - b = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TimnahUpAndDown
