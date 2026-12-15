import VerifiedTalmud.Catalog
/-! 42a:3. The first flag marks strings that hang down, the second strings separated as Abaye requires. Tzitzit means strings that hang down, like a lock of hair. The flags are as before. Abaye requires the strings to be separated like a gentile’s lock of hair. -/
namespace Talmud.FringesLikeAHangingLock
open Catalog

def words : List String := ["ת\"ר", "ציצית", "אין", "ציצית", "אלא", "ענף", "וכן", "הוא", "אומר", "(יחזקאל", "ח,", "ג)", "ויקחני", "בציצית", "ראשי", "ואמר", "אביי", "וצריך", "לפרודה", "כי", "צוציתא", "דארמאי"]

abbrev validFringes (hanging separated : Bool) : Bool := hanging && separated

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 15).take 2 = ["ואמר", "אביי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 4 = ["אין", "ציצית", "אלא", "ענף"]) ∧
    (validFringes h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 2 = ["וצריך", "לפרודה"]) ∧
    (validFringes true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FringesLikeAHangingLock
