import VerifiedTalmud.Catalog
/-! 35a:6. Ḥiyya describes a sieve-like appearance and Rav gives a purity rule. The list pairs the speakers with the namesake of the well identified in each passage. A mobile spring satisfies the positive rule. The predicate tracks the scope of this statement alone. -/
namespace Talmud.MiriamsWellInTwoTeachings
open Catalog

def words : List String := ["א\"ר", "חייא", "הרוצה", "לראות", "בארה", "של", "מרים", "יעלה", "לראש", "הכרמל", "ויצפה", "ויראה", "כמין", "כברה", "בים", "וזו", "היא", "בארה", "של", "מרים", "אמר", "רב", "מעין", "המיטלטל", "טהור", "וזהו", "בארה", "של", "מרים:"]

abbrev accounts := [(«rabbi-chiyya»,«miriam»),(«rav»,«miriam»)]
abbrev pureByRule (mobile spring : Bool) := mobile && spring

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 0).take 2 = ["א\"ר", "חייא"]) else
  if p = «miriam» then decide ((words.drop 6).take 1 = ["מרים"]) else
  if p = «rav» then decide ((words.drop 20).take 3 = ["אמר", "רב", "מעין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «miriam» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 9 = ["ויראה", "כמין", "כברה", "בים", "וזו", "היא", "בארה", "של", "מרים"] ∧
     (words.drop 25).take 4 = ["וזהו", "בארה", "של", "מרים:"]) ∧
    (accounts.map Prod.snd = [«miriam»,«miriam»] ∧ accounts.map Prod.fst = [«rabbi-chiyya»,«rav»]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «miriam» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 5 = ["אמר", "רב", "מעין", "המיטלטל", "טהור"]) ∧
    (pureByRule true s = s ∧ pureByRule true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MiriamsWellInTwoTeachings
