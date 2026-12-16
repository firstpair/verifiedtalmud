import VerifiedTalmud.Catalog
/-! 105a:17. The first reading links the wording in Numbers to the description of Haman in Esther. The subject is identified in the aligned account. Mar son of Ravina offers the alternative concerning the donkey. The quotation from Judges begins here and continues across the page. -/
namespace Talmud.TwoVerbalLinksInTheBalaamDispute
open Catalog

def words : List String := ["קוסם", "באמתו", "היה", "כתיב", "הכא", "נופל", "וגלוי", "עינים", "וכתיב", "התם", "(אסתר", "ז,", "ח)", "והנה", "המן", "נופל", "על", "המטה", "וגו'", "איתמר", "מר", "זוטרא", "אמר", "קוסם", "באמתו", "היה", "מר", "בריה", "דרבינא", "אמר", "שבא", "על", "אתונו", "מ\"ד", "קוסם", "באמתו", "היה", "כדאמרן", "ומ\"ד", "בא", "על", "אתונו", "היה", "כתיב", "הכא", "(במדבר", "כד,", "ט)", "כרע", "שכב", "וכתיב", "התם", "(שופטים", "ה,", "כז)", "בין", "רגליה"]

abbrev proofs467 (zutra : Bool) := if zutra then ("fallen","Esther") else ("lay down","Judges")

def inPassage (p : Person) : Bool :=
  if p = «balaam» then decide ((words.drop 0).take 3 = ["קוסם", "באמתו", "היה"]) else
  if p = «haman» then decide ((words.drop 14).take 1 = ["המן"]) else
  if p = «mar-zutra» then decide ((words.drop 20).take 2 = ["מר", "זוטרא"]) else
  if p = «mar-b-ravina» then decide ((words.drop 26).take 3 = ["מר", "בריה", "דרבינא"]) else
  false

theorem textualCase  :
    (inPassage «balaam» = true ∧
     inPassage «haman» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «mar-b-ravina» = true ∧
     (words.drop 5).take 3 = ["נופל", "וגלוי", "עינים"] ∧
     (words.drop 13).take 5 = ["והנה", "המן", "נופל", "על", "המטה"] ∧
     (words.drop 20).take 6 = ["מר", "זוטרא", "אמר", "קוסם", "באמתו", "היה"]) ∧
    (proofs467 true = ("fallen","Esther")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (z : Bool) :
    (inPassage «balaam» = true ∧
     inPassage «haman» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «mar-b-ravina» = true ∧
     (words.drop 26).take 7 = ["מר", "בריה", "דרבינא", "אמר", "שבא", "על", "אתונו"] ∧
     (words.drop 48).take 2 = ["כרע", "שכב"] ∧
     (words.drop 55).take 2 = ["בין", "רגליה"]) ∧
    ((proofs467 z).2 = "Judges" ↔ z = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.TwoVerbalLinksInTheBalaamDispute
