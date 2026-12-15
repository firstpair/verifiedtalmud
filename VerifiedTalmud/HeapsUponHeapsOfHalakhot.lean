import VerifiedTalmud.Catalog
/-! 21b:24–25. Illustrative count: each thorn of each letter yields heaps of halakhot, so with many thorns the total grows; no thorn yields none. In whom are the words of Torah found; the answer follows on the next page. Every additional thorn adds its heaps. -/
namespace Talmud.HeapsUponHeapsOfHalakhot
open Catalog

def paragraph24 : List String := ["קווצותיו", "תלתלים", "אמר", "רב", "חסדא", "אמר", "מר", "עוקבא", "מלמד", "שיש", "לדרוש", "על", "כל", "קוץ", "וקוץ", "תילי", "תילים", "של", "הלכות"]
def paragraph25 : List String := ["שחורות", "כעורב", "במי", "אתה", "מוצאן", "במי"]

def words : List String := paragraph24 ++ paragraph25
abbrev halakhot (thorns perThorn : Nat) : Nat := thorns * perThorn

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 1 = ["חסדא"]) else
  if p = «mar-ukva» then decide ((words.drop 7).take 1 = ["עוקבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 9).take 10 = ["שיש", "לדרוש", "על", "כל", "קוץ", "וקוץ", "תילי", "תילים", "של", "הלכות"]) ∧
    (halakhot 3 10 = 30 ∧ halakhot 0 10 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 19).take 5 = ["שחורות", "כעורב", "במי", "אתה", "מוצאן"]) ∧
    (halakhot 4 10 > halakhot 3 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeapsUponHeapsOfHalakhot
