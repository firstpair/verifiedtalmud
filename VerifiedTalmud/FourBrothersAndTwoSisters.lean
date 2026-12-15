import VerifiedTalmud.Catalog
/-! 27b:8–9. Four brothers, two married to two sisters, leave two unmarried brothers; the widows who are sisters perform ḥalitza and do not enter levirate marriage. He says he does not know who taught sisters; without the sisters clause the widow could enter levirate marriage. -/
namespace Talmud.FourBrothersAndTwoSisters
open Catalog

def paragraph8 : List String := ["איתיביה", "ר'", "יוסי", "בר", "חנינא", "לרבי", "יוחנן", "ארבעה", "אחין", "ב'", "מהם", "נשואים", "ב'", "אחיות", "ומתו", "הנשואין", "את", "האחיות", "הרי", "אלו", "חולצות", "ולא", "מתייבמות", "ואמאי", "ליקו", "חד", "מינייהו", "לחלוץ", "לה", "לשנייה", "ותיהוי", "ראשונה", "לגבי", "אידך", "כיבמה", "שהותרה", "ונאסרה", "וחזרה", "והותרה", "תחזור", "להיתירה", "הראשון"]
def paragraph9 : List String := ["א\"ל", "אחיות", "איני", "יודע", "מי", "שנאן", "ולימא", "ליה", "מאי", "חולצות", "נמי", "דקתני", "חולצת", "חדא", "חולצות", "קתני"]

def words : List String := paragraph8 ++ paragraph9
abbrev brothers : Nat := 4
abbrev married : Nat := 2
abbrev mayYibbum (sisters : Bool) : Bool := !sisters

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 4 = ["ר'", "יוסי", "בר", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 7 = ["ארבעה", "אחין", "ב'", "מהם", "נשואים", "ב'", "אחיות"]) ∧
    (brothers - married = 2 ∧ mayYibbum true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 43).take 5 = ["אחיות", "איני", "יודע", "מי", "שנאן"]) ∧
    (mayYibbum false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourBrothersAndTwoSisters
