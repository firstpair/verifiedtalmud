import VerifiedTalmud.Catalog
/-! 55a:6–7. If the husband told witnesses “see this bill I give her” and then told her “take this promissory note”, she is divorced. The flags mark the statement to the witnesses and an annulment made before them. Had he annulled the bill he would have told the witnesses; he spoke so to her out of embarrassment. Only an annulment before witnesses undoes it. -/
namespace Talmud.BillOrPromissoryNote
open Catalog

def paragraph6 : List String := ["גמ׳", "אמר", "רבא", "מעדותו", "של", "רבי", "יוחנן", "בן", "גודגדא", "אמר", "לעדים", "ראו", "גט", "זה", "שאני", "נותן", "לה", "וחזר", "ואמר", "לה", "כנסי", "שטר", "חוב", "זה", "הרי", "זו", "מגורשת", "מי", "לא", "אמר", "ר'", "יוחנן", "בן", "גודגדא", "לא", "בעינן", "דעתה", "ה\"נ", "לא", "בעינן", "דעתה"]
def paragraph7 : List String := ["פשיטא", "מהו", "דתימא", "כיון", "דאמר", "כנסי", "שטר", "חוב", "זה", "בטולי", "בטליה", "קמ\"ל", "אם", "איתא", "דבטליה", "לעדים", "הוה", "אמר", "להו", "והאי", "דקאמר", "הכי", "משום", "כיסופא:"]

def words : List String := paragraph6 ++ paragraph7
abbrev divorced (toldWitnessesGet annulledBeforeWitnesses : Bool) : Bool := toldWitnessesGet && !annulledBeforeWitnesses

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yohanan-b-gudgada» then decide ((words.drop 3).take 6 = ["מעדותו", "של", "רבי", "יוחנן", "בן", "גודגדא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 24).take 3 = ["הרי", "זו", "מגורשת"]) ∧
    (divorced true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 53).take 7 = ["אם", "איתא", "דבטליה", "לעדים", "הוה", "אמר", "להו"]) ∧
    (divorced g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.BillOrPromissoryNote
