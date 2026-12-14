import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 155b:3–4. The flags mark placing food into its mouth and stuffing it beyond its need. One may place food into its mouth but may not stuff it. Rav Yehuda explains stuffing as making a trough in its stomach; Rav Yirmeya of Difti saw an Arab camel that ate a kor and carried a kor, so it held as much as its load. The number is the kor. -/
namespace Talmud.CamelFeedingAndTheKor
open Catalog

def paragraph3 : List String := ["מתני׳", "אין", "אובסין", "את", "הגמל", "ולא", "דורסין", "אבל", "מלעיטין", "ואין", "מאמירין", "את", "העגלים", "אבל", "מלעיטין", "ומהלקטין", "לתרנגולין", "ונותנין", "מים", "למורסן", "אבל", "לא", "גובלין", "ואין", "נותנין", "מים", "לפני", "דבורים", "ולפני", "יונים", "שבשובך", "אבל", "נותנין", "לפני", "אווזין", "ותרנגולין", "ולפני", "יוני", "הרדיסיות:"]
def paragraph4 : List String := ["גמ׳", "מאי", "אין", "אובסין", "אמר", "רב", "יהודה", "אין", "עושין", "לה", "אבוס", "בתוך", "מעיה", "מי", "איכא", "כי", "האי", "גוונא", "אין", "וכדאמר", "רב", "ירמיה", "מדיפתי", "לדידי", "חזי", "לי", "ההוא", "טייעא", "דאכלא", "כורא", "ואטעינא", "כורא:"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayFeed (intoMouth overfill : Bool) : Bool := intoMouth && !overfill
abbrev carried (eaten load : Nat) : Nat := eaten + load

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 44).take 2 = ["רב", "יהודה"]) else
  if p = «rav-yirmeyah-of-difti» then decide ((words.drop 59).take 3 = ["רב", "ירמיה", "מדיפתי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 1).take 4 = ["אין", "אובסין", "את", "הגמל"]) ∧
    (mayFeed m true = false ∧ mayFeed true false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (k : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 67).take 3 = ["דאכלא", "כורא", "ואטעינא"]) ∧
    (carried k k = 2 * k) := by
  refine ⟨by decide, ?_⟩
  unfold carried
  omega

end Talmud.CamelFeedingAndTheKor
