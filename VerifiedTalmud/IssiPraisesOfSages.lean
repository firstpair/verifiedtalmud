import VerifiedTalmud.Catalog
/-! 67a:7–9. Tag the heap of nuts as one and the well-stocked shop as two. The model records only these two entries of the list. Let mine be the teachings selected, best the choice part they were taken from and all the whole body of teachings. -/
namespace Talmud.IssiPraisesOfSages
open Catalog

def paragraph7 : List String := ["אמר", "לו", "שתוק", "בני", "שתוק", "לא", "ראית", "את", "ר'", "יוסי", "אילמלי", "ראיתו", "נמוקו", "עמו"]
def paragraph8 : List String := ["דתניא", "איסי", "בן", "יהודה", "היה", "מונה", "שבחן", "של", "חכמים", "ר\"מ", "חכם", "וסופר", "ר'", "יהודה", "חכם", "לכשירצה", "ר'", "טרפון", "גל", "של", "אגוזין", "ר'", "ישמעאל", "חנות", "מיוזנת", "ר\"ע", "אוצר", "בלום", "ר'", "יוחנן", "בן", "נורי", "קופת", "הרוכלים", "רבי", "אלעזר", "בן", "עזריה", "קופה", "של", "בשמים", "משנת", "ר'", "אליעזר", "בן", "יעקב", "קב", "ונקי", "ר'", "יוסי", "נמוקו", "עמו", "רבי", "שמעון", "טוחן", "הרבה", "ומוציא", "קימעא"]
def paragraph9 : List String := ["תנא", "משכח", "קימעא", "ומה", "שמוציא", "אינו", "מוציא", "אלא", "סובין", "וכן", "אמר", "ר\"ש", "לתלמידיו", "בניי", "שנו", "מדותי", "שמדותי", "תרומות", "מתרומות", "מידותיו", "של", "ר\"ע"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev praise (p : Person) : Option Nat := if p = «rabbi-tarfon» then some 1 else if p = «rabbi-yishmael-b-elisha» then some 2 else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 3 = ["את", "ר'", "יוסי"]) else
  if p = «issi-b-yehudah» then decide ((words.drop 15).take 3 = ["איסי", "בן", "יהודה"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 31).take 1 = ["טרפון"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 36).take 2 = ["ישמעאל", "חנות"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «issi-b-yehudah» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 30).take 9 = ["ר'", "טרפון", "גל", "של", "אגוזין", "ר'", "ישמעאל", "חנות", "מיוזנת"]) ∧
    (praise «rabbi-tarfon» = some 1 ∧ praise «rabbi-yishmael-b-elisha» = some 2 ∧ praise «rabbi-tarfon» ≠ praise «rabbi-yishmael-b-elisha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (mine best all : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «issi-b-yehudah» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 88).take 3 = ["שמדותי", "תרומות", "מתרומות"]) ∧
    (mine ≤ best → best ≤ all → mine ≤ all) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.IssiPraisesOfSages
