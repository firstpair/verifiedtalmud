import VerifiedTalmud.Catalog
/-! 8a:11–12. The first flag marks Rabbi Yehuda’s view and the second that she is beautiful. He fears improper thoughts; the Rabbis do not. m counts the cloths for a man and w those for a woman, one in front and one behind. -/
namespace Talmud.ExposingTheSotahAndTheCondemned
open Catalog

def paragraph11 : List String := ["ר'", "יהודה", "אומר", "אם", "היה", "לבה", "וכו'", "למימרא", "דר'", "יהודה", "חייש", "להרהורא", "ורבנן", "לא", "חיישי"]
def paragraph12 : List String := ["והא", "איפכא", "שמעינן", "להו", "דתניא", "האיש", "מכסין", "אותו", "פרק", "אחד", "מלפניו", "והאשה", "שני", "פרקים", "אחד", "מלפניה", "ואחד", "מלאחריה", "מפני", "שכולה", "ערוה", "דברי", "רבי", "יהודה", "וחכ\"א", "האיש", "נסקל", "ערום", "ואין", "האשה", "נסקלת", "ערומה"]

def words : List String := paragraph11 ++ paragraph12
abbrev exposes (yehuda beautiful : Bool) := !(yehuda && beautiful)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  false

theorem textualCase (y b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 8 = ["למימרא", "דר'", "יהודה", "חייש", "להרהורא", "ורבנן", "לא", "חיישי"]) ∧
    (exposes y b = false ↔ y = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases b <;> decide

theorem consequence (m w : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 9 = ["האיש", "מכסין", "אותו", "פרק", "אחד", "מלפניו", "והאשה", "שני", "פרקים"]) ∧
    (m = 1 → w = 2 → m < w ∧ w - m = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ExposingTheSotahAndTheCondemned
