import VerifiedTalmud.Catalog
/-! 85b:13–14. Count the exact word in the narrative of Joab’s search and in the reply about local oil use. No causal claim is assumed. Read a myriad as ten thousand. Assume a uniform illustrative price in the same currency and no fees. -/
namespace Talmud.TekoaAndTheOilOfAsher
open Catalog

def paragraph13 : List String := ["גמ׳", "(שמואל", "ב", "יד,", "ב)", "וישלח", "יואב", "תקועה", "ויקח", "משם", "אשה", "חכמה", "מאי", "שנא", "תקועה", "אמר", "רבי", "יוחנן", "מתוך", "שרגילין", "בשמן", "זית", "חכמה", "מצויה", "בהן:"]
def paragraph14 : List String := ["תנו", "רבנן", "(דברים", "לג,", "כד)", "וטובל", "בשמן", "רגלו", "זה", "חלקו", "של", "אשר", "שמושך", "שמן", "כמעין", "אמרו", "פעם", "אחת", "נצרכו", "להן", "אנשי", "לודקיא", "בשמן", "מינו", "להן", "פולמוסטוס", "אחד", "אמרו", "לו", "לך", "והבא", "לנו", "שמן", "במאה", "ריבוא"]

def words : List String := paragraph13 ++ paragraph14
abbrev budget := 100 * 10000

def inPassage (p : Person) : Bool :=
  if p = «yoav» then decide ((words.drop 6).take 1 = ["יואב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 2 = ["רבי", "יוחנן"]) else
  if p = «asher» then decide ((words.drop 36).take 1 = ["אשר"]) else
  false

theorem textualCase  :
    (inPassage «yoav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «asher» = true ∧
     (words.drop 5).take 7 = ["וישלח", "יואב", "תקועה", "ויקח", "משם", "אשה", "חכמה"] ∧
     (words.drop 18).take 7 = ["מתוך", "שרגילין", "בשמן", "זית", "חכמה", "מצויה", "בהן:"]) ∧
    (paragraph13.count "חכמה" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «yoav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «asher» = true ∧
     (words.drop 33).take 7 = ["זה", "חלקו", "של", "אשר", "שמושך", "שמן", "כמעין"] ∧
     (words.drop 54).take 6 = ["לך", "והבא", "לנו", "שמן", "במאה", "ריבוא"]) ∧
    (100 * n = budget ↔ n = 10000) := by
  refine ⟨by decide, ?_⟩
  unfold budget; omega

end Talmud.TekoaAndTheOilOfAsher
