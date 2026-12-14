import VerifiedTalmud.Catalog
/-! 94a:10–11. The record stores Rav as the source of the assessment, reported by Rav Yehuda. The first flag marks a full divorce, the second the trace of a bill of divorce that separates her from her husband without permitting her to others. -/
namespace Talmud.PearlAndShard
open Catalog

def paragraph10 : List String := ["זה", "מדרש", "דרש", "רבי", "אלעזר", "בן", "מתיא", "וכו':", "אמר", "רב", "יהודה", "אמר", "רב", "הוה", "ליה", "לר'", "אלעזר", "למדרש", "ביה", "מרגניתא", "ודרש", "ביה", "חספא"]
def paragraph11 : List String := ["מאי", "מרגניתא", "דתניא", "(ויקרא", "כא,", "ז)", "ואשה", "גרושה", "מאישה", "אפילו", "לא", "נתגרשה", "אלא", "מאישה", "פסולה", "לכהונה", "והיינו", "ריח", "הגט", "דפוסל", "בכהונה:"]

def words : List String := paragraph10 ++ paragraph11
abbrev assessedBy (p : Person) : Option Person := if p = «rebbi-eleazar-b-matthias» then some «rav» else none
abbrev unfit (fullDivorce traceOnly : Bool) := fullDivorce || traceOnly

def inPassage (p : Person) : Bool :=
  if p = «rebbi-eleazar-b-matthias» then decide ((words.drop 2).take 5 = ["דרש", "רבי", "אלעזר", "בן", "מתיא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 10).take 4 = ["יהודה", "אמר", "רב", "הוה"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-eleazar-b-matthias» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 6 = ["למדרש", "ביה", "מרגניתא", "ודרש", "ביה", "חספא"]) ∧
    (assessedBy «rebbi-eleazar-b-matthias» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rebbi-eleazar-b-matthias» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 32).take 7 = ["אפילו", "לא", "נתגרשה", "אלא", "מאישה", "פסולה", "לכהונה"]) ∧
    (unfit f true = true ∧ unfit false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PearlAndShard
