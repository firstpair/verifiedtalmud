import VerifiedTalmud.Catalog
/-! 98b:4. The flags mark that the animals became blemished and that the owner stipulated. They are eaten as blemished firstborns. The flags mark that he brings a fat animal and that he stipulates that the Paschal sanctity rest on it. Both are needed. -/
namespace Talmud.WaitUntilTheyAreBlemished
open Catalog

def words : List String := ["ורבנן", "היכי", "עבדינן", "אמר", "רבא", "נמתין", "לו", "עד", "שיוממו", "ויביא", "בהמה", "שמינה", "ולימא", "כל", "היכא", "דאיתיה", "לפסח", "תחול", "עליה", "דהאי", "ואכיל", "להו", "בתורת", "בכור", "בעל", "מום:"]

abbrev eatenAsFirstborn (blemished stipulated : Bool) : Bool := blemished && stipulated
abbrev coversPesach (broughtFat stipulates : Bool) : Bool := broughtFat && stipulates

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 3 = ["אמר", "רבא", "נמתין"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["נמתין", "לו", "עד", "שיוממו"]) ∧
    (eatenAsFirstborn false s = false ∧ eatenAsFirstborn true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 3 = ["ויביא", "בהמה", "שמינה"]) ∧
    (coversPesach true true = true ∧ coversPesach b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WaitUntilTheyAreBlemished
