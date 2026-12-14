import VerifiedTalmud.Catalog
/-! 15a:17–18. Each rule is a pair: whether one may bless silently from the outset, and whether one has fulfilled the duty after the fact. Rabbi Yosei denies both; the baraita forbids it from the outset but accepts it after the fact. A rule fits the baraita only when it forbids silent blessing from the outset and accepts it after the fact. Rabbi Yehuda accepts it even from the outset, Rabbi Yosei not even after the fact. -/
namespace Talmud.SilentBlessingFitsNeitherTanna
open Catalog

def paragraph17 : List String := ["במאי", "אוקימתא", "כר'", "יוסי", "ואלא", "הא", "דתניא", "לא", "יברך", "אדם", "בהמ\"ז", "בלבו", "ואם", "בירך"]
def paragraph18 : List String := ["יצא", "מני", "לא", "ר'", "יוסי", "ולא", "ר'", "יהודה", "דאי", "ר'", "יהודה", "הא", "אמר", "לכתחלה", "נמי", "יצא", "אי", "ר'", "יוסי", "דיעבד", "נמי", "לא"]

def words : List String := paragraph17 ++ paragraph18
abbrev yehudaRule : Bool × Bool := (true, true)
abbrev yoseiRule : Bool × Bool := (false, false)
abbrev baraitaRule : Bool × Bool := (false, true)
abbrev fits (r s : Bool × Bool) : Bool := r.1 == s.1 && r.2 == s.2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 2 = ["יוסי", "ולא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 2 = ["יהודה", "דאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 2 = ["במאי", "אוקימתא"]) ∧
    (fits baraitaRule yoseiRule = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 5 = ["הא", "אמר", "לכתחלה", "נמי", "יצא"]) ∧
    ((fits (a, b) baraitaRule = true ↔ a = false ∧ b = true) ∧ fits yehudaRule baraitaRule = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SilentBlessingFitsNeitherTanna
