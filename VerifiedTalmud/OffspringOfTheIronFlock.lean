import VerifiedTalmud.Catalog
/-! 16b:9–12. Generation 1 is the offspring, 2 their offspring, 3 the next. The flag selects Rav Yehuda. The gentile’s claim reaches the grandchildren too. -/
namespace Talmud.OffspringOfTheIronFlock
open Catalog

def paragraph9 : List String := ["העמיד", "ולדותיהן", "תחת", "אמותיהן", "ולדי", "ולדות", "פטורים:", "א\"ר", "הונא", "ולדות", "פטורין", "וולדי", "ולדותיהן", "חייבין", "ורב", "יהודה", "אמר", "ולדי", "ולדות", "נמי", "פטורין", "וולדי", "ולדי", "ולדות", "חייבין"]
def paragraph10 : List String := ["תנן", "העמיד", "ולדות", "תחת", "אמותיהן", "ולדי", "ולדות", "פטורין", "טעמא", "דהעמיד", "הא", "לא", "העמיד", "לא", "תיובתא", "דרב", "יהודה"]
def paragraph11 : List String := ["אמר", "לך", "רב", "יהודה", "הוא", "הדין", "אע\"ג", "דלא", "העמיד", "והא", "קמ\"ל", "אפילו", "העמיד", "נמי"]
def paragraph12 : List String := ["דאורחיה", "דעובד", "כוכבים", "למיתפס", "בנה", "והוי", "כמי", "דלא", "העמיד", "ולדי", "ולדות", "פטורין", "וולדי", "ולדי", "ולדות", "חייבין"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev exempt (yehudaView : Bool) (generation : Nat) : Bool := generation ≤ (if yehudaView then 2 else 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 8).take 1 = ["הונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 15).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 9).take 5 = ["ולדות", "פטורין", "וולדי", "ולדותיהן", "חייבין"]) ∧
    (exempt false 1 = true ∧ exempt false 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 65).take 7 = ["ולדי", "ולדות", "פטורין", "וולדי", "ולדי", "ולדות", "חייבין"]) ∧
    (exempt true 2 = true ∧ exempt true 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OffspringOfTheIronFlock
