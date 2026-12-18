import VerifiedTalmud.Catalog
/-! 39a:12. Rav Pappa asks at 39a:11. Assume the competing purpose of removing odor would leave the dill useful after flavor transfer. Test the loss of food status. Hold other conditions for susceptibility fixed. Loss of food status identifies both the flavor purpose and its completion. -/
namespace Talmud.DillAfterFlavorTransfer
open Catalog

def words : List String := ["ת\"ש", "השבת", "משנתנה", "טעם", "בקדירה", "אין", "בה", "משום", "תרומה", "ואינה", "מטמאה", "טומאת", "אוכלים", "שמע", "מינה", "למתוקי", "טעמא", "עבדי", "לה", "שמע", "מינה"]

def context39ap11 : List String := ["אמר", "רב", "פפא", "פשיטא", "לי", "מיא", "דסלקא", "כסלקא", "ומיא", "דלפתא", "כלפתא", "ומיא", "דכולהו", "שלקי", "ככולהו", "שלקי", "בעי", "רב", "פפא", "מיא", "דשיבתא", "מאי", "למתוקי", "טעמא", "עבדי", "או", "לעבורי", "זוהמא", "עבדי", "לה"]
abbrev food2130 (flavorPurpose spent : Bool) := !(flavorPurpose && spent)
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context39ap11.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 1).take 8 = ["השבת", "משנתנה", "טעם", "בקדירה", "אין", "בה", "משום", "תרומה"]) ∧
    (food2130 f true = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 10 = ["ואינה", "מטמאה", "טומאת", "אוכלים", "שמע", "מינה", "למתוקי", "טעמא", "עבדי", "לה"]) ∧
    (food2130 f s = false ↔ f = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.DillAfterFlavorTransfer
