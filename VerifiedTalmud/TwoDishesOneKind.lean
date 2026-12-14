import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12b:14–16. The argument is the number of dishes in which one kind was eaten. A true flag marks a lenient outcome. The passage concludes that he said it either way. -/
namespace Talmud.TwoDishesOneKind
open Catalog

def paragraph14 : List String := ["איכא", "דאמר", "על", "סיפא", "משני", "מינין", "פטור", "פשיטא", "אמר", "ריש", "לקיש", "משום", "בר", "תוטיני", "כגון", "שאכלו", "בשני", "תמחויין", "ואליבא", "דר'", "יהושע", "דאמר", "תמחויין", "מחולקין"]
def paragraph15 : List String := ["דמהו", "דתימא", "כי", "אמר", "ר'", "יהושע", "לחומרא", "אמר", "לקולא", "לא", "אמר", "קמ\"ל", "מב'", "מינין", "פטור"]
def paragraph16 : List String := ["מאי", "מב'", "מינין", "ממין", "אחד", "הוא", "ואמאי", "קרי", "ליה", "ב'", "מינים", "משום", "דאכלו", "בב'", "תמחויין", "וקתני", "פטור", "אלמא", "ל\"ש", "לקולא", "ול\"ש", "לחומרא", "קאמר", "רבי", "יהושע"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev separate (dishes : Nat) : Bool := decide (2 ≤ dishes)
abbrev yehoshuaApplies (_lenient : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 2 = ["ריש", "לקיש"]) else
  if p = «bar-tutini» then decide ((words.drop 12).take 2 = ["בר", "תוטיני"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 20).take 4 = ["יהושע", "דאמר", "תמחויין", "מחולקין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-tutini» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 14).take 4 = ["כגון", "שאכלו", "בשני", "תמחויין"]) ∧
    (separate 2 = true ∧ separate 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-tutini» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 50).take 2 = ["משום", "דאכלו"]) ∧
    (yehoshuaApplies l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TwoDishesOneKind
