import VerifiedTalmud.Catalog
/-! 53a:6–8. Exclude each proposed exception under the extended reading. Compare adult and minor priests separately from exchanges. -/
namespace Talmud.PriestlyPortionsAndExchange
open Catalog

def paragraph6 : List String := ["יכול", "לא", "יחלקו", "מחבת", "כנגד", "מרחשת", "ומרחשת", "כנגד", "מחבת", "שזו", "מעשיהם", "רכים", "וזו", "מעשיהם", "קשים", "אבל", "יחלקו", "מחבת", "כנגד", "מחבת", "ומרחשת", "כנגד", "מרחשת", "שהללו", "והללו", "מעשיהם", "קשים", "אי", "נמי", "מעשיהם", "רכים", "ת\"ל", "(ויקרא", "ז,", "י)", "וחרבה", "לכל", "בני", "אהרן", "תהיה"]
def paragraph7 : List String := ["יכול", "לא", "יחלקו", "בקדש", "הקדשים", "אבל", "יחלקו", "בקדשים", "קלים", "ת\"ל", "(ויקרא", "ז,", "י)", "איש", "כאחיו", "וסמיך", "ליה", "(ויקרא", "ז,", "יב)", "אם", "על", "תודה", "כשם", "שאין", "חולקין", "בקדשי", "קדשים", "כך", "אין", "חולקים", "בקדשים", "קלים"]
def paragraph8 : List String := ["איש", "איש", "חולק", "אפי'", "בעל", "מום", "ואין", "הקטן", "חולק", "ואפי'", "תם", "סתם", "ספרא", "מני", "ר'", "יהודה", "והוא", "קאמר", "דלית", "בה", "דין", "חלוקה", "כלל", "ש\"מ"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev exchange (extendLower extendSame lower sameKind : Bool) := (lower && !extendLower) || (sameKind && !extendSame)
abbrev share (adult blemish : Bool) := (adult && blemish) || (adult && !blemish)

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 38).take 1 = ["אהרן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 87).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 3 = ["מחבת", "כנגד", "מחבת"] ∧
     (words.drop 63).take 10 = ["כשם", "שאין", "חולקין", "בקדשי", "קדשים", "כך", "אין", "חולקים", "בקדשים", "קלים"]) ∧
    (exchange true true l s = false ∧ (exchange false false l s = true ↔ l = true ∨ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 74).take 10 = ["איש", "חולק", "אפי'", "בעל", "מום", "ואין", "הקטן", "חולק", "ואפי'", "תם"]) ∧
    (share true b = true ∧ share false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PriestlyPortionsAndExchange
