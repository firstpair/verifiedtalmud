import VerifiedTalmud.Catalog
/-! 104a:5. In a material implication model of Rav Yehuda’s report from Rav, any one of the three losses rules out the loan of the two loaves under the stated premise. The modeled conditional permits absence of all three losses with or without the loan. It cannot by itself establish the converse about Jonathan and David. -/
namespace Talmud.JonathanAndTwoLoaves
open Catalog

def words : List String := ["ושגגתה", "עולה", "זדון", "דאמר", "רב", "יהודה", "אמר", "רב", "אלמלי", "הלווהו", "יהונתן", "לדוד", "שתי", "ככרות", "לחם", "לא", "נהרגה", "נוב", "עיר", "הכהנים", "ולא", "נטרד", "דואג", "האדמי", "ולא", "נהרג", "שאול", "ושלשת", "בניו"]

def account (lent nob doeg royal : Bool) := lent = true → nob = false ∧ doeg = false ∧ royal = false

def inPassage (p : Person) : Bool :=
  if p = «jonathan1» then decide ((words.drop 10).take 1 = ["יהונתן"]) else
  if p = «king-david» then decide ((words.drop 11).take 1 = ["לדוד"]) else
  if p = «doeg» then decide ((words.drop 22).take 1 = ["דואג"]) else
  if p = «king-saul» then decide ((words.drop 26).take 1 = ["שאול"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 6).take 3 = ["אמר", "רב", "אלמלי"]) else
  false

theorem textualCase (l n d s : Bool) :
    (inPassage «jonathan1» = true ∧
     inPassage «king-david» = true ∧
     inPassage «doeg» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 7 = ["אלמלי", "הלווהו", "יהונתן", "לדוד", "שתי", "ככרות", "לחם"] ∧
     (words.drop 15).take 14 = ["לא", "נהרגה", "נוב", "עיר", "הכהנים", "ולא", "נטרד", "דואג", "האדמי", "ולא", "נהרג", "שאול", "ושלשת", "בניו"]) ∧
    (account l n d s → (n || d || s) = true → l = false) := by
  refine ⟨by decide, ?_⟩
  unfold account
  cases l <;> cases n <;> cases d <;> cases s <;> decide

theorem consequence  :
    (inPassage «jonathan1» = true ∧
     inPassage «king-david» = true ∧
     inPassage «doeg» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 7 = ["אלמלי", "הלווהו", "יהונתן", "לדוד", "שתי", "ככרות", "לחם"] ∧
     (words.drop 24).take 5 = ["ולא", "נהרג", "שאול", "ושלשת", "בניו"]) ∧
    (account false false false false ∧ account true false false false) := by
  refine ⟨by decide, ?_⟩
  simp [account]

end Talmud.JonathanAndTwoLoaves
