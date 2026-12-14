import VerifiedTalmud.Catalog
/-! 27b:13–14. The first flag marks that the first verse can be read either way. The second marks the further verse. Each student is counted one generation after his teacher. -/
namespace Talmud.JobServedFromLove
open Catalog

def paragraph13 : List String := ["בו", "ביום", "דרש", "ר'", "יהושע", "בן", "הורקנוס", "לא", "עבד", "איוב", "את", "הקב\"ה", "אלא", "מאהבה", "שנא'", "(איוב", "יג,", "טו)", "הן", "יקטלני", "לו", "אייחל", "ועדיין", "הדבר", "שקול", "לו", "אני", "מצפה", "או", "איני", "מצפה", "ת\"ל", "(איוב", "כז,", "ה)", "עד", "אגוע", "לא", "אסיר", "תומתי", "ממני", "מלמד", "שמאהבה", "עשה"]
def paragraph14 : List String := ["אמר", "רבי", "יהושע", "מי", "יגלה", "עפר", "מעיניך", "רבן", "יוחנן", "בן", "זכאי", "שהיית", "דורש", "כל", "ימיך", "שלא", "עבד", "איוב", "את", "המקום", "אלא", "מיראה", "שנאמר", "(איוב", "א,", "ח)", "איש", "תם", "וישר", "ירא", "אלהים", "וסר", "מרע", "והלא", "יהושע", "תלמיד", "תלמידך", "למד", "שמאהבה", "עשה"]

def words : List String := paragraph13 ++ paragraph14
abbrev settled (ambiguous secondVerse : Bool) := !ambiguous || secondVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hyrcanus» then decide ((words.drop 4).take 3 = ["יהושע", "בן", "הורקנוס"]) else
  if p = «job-of-uz» then decide ((words.drop 9).take 1 = ["איוב"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 44).take 3 = ["אמר", "רבי", "יהושע"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 51).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehoshua-b-hyrcanus» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 22).take 3 = ["ועדיין", "הדבר", "שקול"] ∧
     (words.drop 41).take 3 = ["מלמד", "שמאהבה", "עשה"]) ∧
    (settled true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (t s u : Nat) :
    (inPassage «rabbi-yehoshua-b-hyrcanus» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 77).take 4 = ["והלא", "יהושע", "תלמיד", "תלמידך"]) ∧
    (s = t + 1 → u = s + 1 → u = t + 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.JobServedFromLove
