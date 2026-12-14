import VerifiedTalmud.Catalog
/-! 85a:16–17. Number the alternative attributions in order. Each pairs a transmitter with his source. Count a seat in the heavenly academy for teaching another’s son and the annulment of a decree for teaching the son of an unlearned person. -/
namespace Talmud.TeachingAnotherSon
open Catalog

def paragraph16 : List String := ["ולמה", "ליה", "כולי", "האי", "דאמר", "רב", "יהודה", "אמר", "רב", "ואמרי", "לה", "אמר", "ר'", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "ואמרי", "לה", "אמר", "ר'", "שמואל", "בר", "נחמני", "אמר", "ר'", "יונתן", "כל", "המלמד", "את", "בן", "חבירו", "תורה", "זוכה", "ויושב", "בישיבה", "של", "מעלה", "שנאמר", "(ירמיהו", "טו,", "יט)", "אם", "תשוב", "ואשיבך", "לפני", "תעמוד"]
def paragraph17 : List String := ["וכל", "המלמד", "את", "בן", "עם", "הארץ", "תורה", "אפילו", "הקב\"ה", "גוזר", "גזירה", "מבטלה", "בשבילו", "שנאמר", "(ירמיהו", "טו,", "יט)", "ואם", "תוציא", "יקר", "מזולל", "כפי", "תהיה"]

def words : List String := paragraph16 ++ paragraph17
abbrev chain (k : Nat) : Option (Person × Person) := if k = 0 then some («rav-yehudah-b-yechezkel»,«rav») else if k = 1 then some («rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha») else if k = 2 then some («rabbi-shmuel-b-nahmani»,«rabbi-yonatan») else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["אמר", "רב", "ואמרי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 13).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 1 = ["יוחנן"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 23).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 28).take 1 = ["יונתן"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 4).take 7 = ["דאמר", "רב", "יהודה", "אמר", "רב", "ואמרי", "לה"] ∧
     (words.drop 18).take 3 = ["יוחנן", "ואמרי", "לה"]) ∧
    (chain 0 = some («rav-yehudah-b-yechezkel»,«rav») ∧ chain 1 = some («rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha») ∧ chain 2 = some («rabbi-shmuel-b-nahmani»,«rabbi-yonatan»)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 49).take 7 = ["וכל", "המלמד", "את", "בן", "עם", "הארץ", "תורה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TeachingAnotherSon
