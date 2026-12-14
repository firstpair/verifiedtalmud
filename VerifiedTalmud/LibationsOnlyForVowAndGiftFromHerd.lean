import VerifiedTalmud.Catalog
/-! 90b:11–12. The first flag says the offering comes as a vow or a gift; the second that it is an animal of the herd or flock. The young bull is singled out to teach that only what comes as a vow or gift requires libations. The baraita, in Rabbi Yoshiah’s name, reads “of the herd or of the flock” as excluding the bird burnt offering even though it is a burnt offering. -/
namespace Talmud.LibationsOnlyForVowAndGiftFromHerd
open Catalog

def paragraph11 : List String := ["בן", "בקר", "בכלל", "היה", "ולמה", "יצא", "להקיש", "אליו", "מה", "בן", "בקר", "מיוחד", "בא", "בנדר", "ונדבה", "אף", "כל", "בא", "בנדר", "ונדבה"]
def paragraph12 : List String := ["(במדבר", "טו,", "ג)", "לעשות", "ריח", "ניחוח", "לה'", "מן", "הבקר", "או", "מן", "הצאן", "מה", "תלמוד", "לאמר", "לפי", "שנאמר", "עולה", "שומע", "אני", "אפילו", "עולת", "העוף", "במשמע", "תלמוד", "לאמר", "מן", "הבקר", "או", "מן", "הצאן", "דברי", "ר'", "יאשיה"]

def words : List String := paragraph11 ++ paragraph12
abbrev needsLibations (vowOrGift fromHerdOrFlock : Bool) : Bool := vowOrGift && fromHerdOrFlock

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 51).take 3 = ["דברי", "ר'", "יאשיה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 15).take 5 = ["אף", "כל", "בא", "בנדר", "ונדבה"]) ∧
    (needsLibations false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 51).take 3 = ["דברי", "ר'", "יאשיה"]) ∧
    (needsLibations v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.LibationsOnlyForVowAndGiftFromHerd
