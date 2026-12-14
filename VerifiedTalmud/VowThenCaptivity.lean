import VerifiedTalmud.Catalog
/-! 52a:8–9. Sumkhos told Rabbi Natan the reasonable case is a vow made before the captivity; a vow after it is suspected of trickery. The first flag records the vow before the captivity, the second that she vowed; if she vowed the order does not matter. -/
namespace Talmud.VowThenCaptivity
open Catalog

def paragraph8 : List String := ["ותו", "אמר", "ר'", "נתן", "שאלתי", "את", "סומכוס", "כשאמר", "רבי", "יהושע", "נותן", "לה", "כתובתה", "ואינו", "פודה", "כשהדירה", "ולבסוף", "נשבית", "או", "בשנשבית", "ולבסוף", "הדירה", "ואמר", "לא", "שמעתי"]
def paragraph9 : List String := ["ואי", "דנדרה", "איהי", "מה", "לי", "הדירה", "ולבסוף", "נשבית", "מה", "לי", "נשבית", "ולבסוף", "הדירה"]

def words : List String := paragraph8 ++ paragraph9
abbrev exempt (vowBeforeCapture sheVowed : Bool) := vowBeforeCapture || sheVowed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 3).take 4 = ["נתן", "שאלתי", "את", "סומכוס"]) else
  if p = «sumkhos» then decide ((words.drop 6).take 1 = ["סומכוס"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 9).take 4 = ["יהושע", "נותן", "לה", "כתובתה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «sumkhos» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 15).take 3 = ["כשהדירה", "ולבסוף", "נשבית"]) ∧
    (exempt true false = true ∧ exempt false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «sumkhos» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 28).take 8 = ["מה", "לי", "הדירה", "ולבסוף", "נשבית", "מה", "לי", "נשבית"]) ∧
    (exempt v true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.VowThenCaptivity
