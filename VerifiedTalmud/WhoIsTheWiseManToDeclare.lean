import VerifiedTalmud.Catalog
/-! 85a:23. The first flag marks a wise man who understands, the second one to whom the Lord has spoken. The verse asks for either to explain the matter. The flags are as above. Why the land was lost; one who neither understands nor received prophecy cannot declare it. The answer, given in the next paragraph, is not modeled. -/
namespace Talmud.WhoIsTheWiseManToDeclare
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "מאי", "דכתיב", "(ירמיהו", "ט,", "יא)", "מי", "האיש", "החכם", "ויבן", "את", "זאת", "ואשר", "דבר", "פי", "ה'", "אליו", "ויגידה", "על", "מה", "אבדה", "הארץ", "דבר", "זה"]

abbrev canDeclare (wiseToUnderstand prophet : Bool) := wiseToUnderstand || prophet

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "מאי"]) else
  false

theorem textualCase (p w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 6 = ["מי", "האיש", "החכם", "ויבן", "את", "זאת"]) ∧
    (canDeclare true p = true ∧ canDeclare w true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 21).take 5 = ["ויגידה", "על", "מה", "אבדה", "הארץ"]) ∧
    (canDeclare false false = false ∧ canDeclare true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhoIsTheWiseManToDeclare
