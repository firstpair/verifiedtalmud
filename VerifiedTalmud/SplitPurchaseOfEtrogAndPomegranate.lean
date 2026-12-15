import VerifiedTalmud.Catalog
/-! 21a:15. The homeowner authorized an etrog and the agent diverted a peruta to another fruit. Count partial execution under this reading. Use the full allocation as a proxy for the requested large etrog in this example. Compare only the homeowner. -/
namespace Talmud.SplitPurchaseOfEtrogAndPomegranate
open Catalog

def words : List String := ["נתן", "לו", "שתי", "פרוטות", "ואמר", "לו", "לך", "והבא", "לי", "אתרוג", "והלך", "והביא", "לו", "באחת", "אתרוג", "ובאחת", "רימון", "שניהם", "מעלו", "רבי", "יהודה", "אומר", "בעה\"ב", "לא", "מעל", "שהוא", "אומר", "לו", "אתרוג", "גדול", "הייתי", "מבקש", "והבאת", "לי", "קטן", "ורע"]

abbrev misuse (strict : Bool) (etrog other : Nat) : Prop × Prop := (0 < etrog ∧ (strict = false ∨ etrog = 2), 0 < other)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 6 = ["באחת", "אתרוג", "ובאחת", "רימון", "שניהם", "מעלו"]) ∧
    ((misuse false 1 1).1 ∧ (misuse false 1 1).2) := by
  refine ⟨by decide, ?_⟩
  simp

theorem consequence (e o : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 6 = ["רבי", "יהודה", "אומר", "בעה\"ב", "לא", "מעל"] ∧
     (words.drop 28).take 8 = ["אתרוג", "גדול", "הייתי", "מבקש", "והבאת", "לי", "קטן", "ורע"]) ∧
    (e + o = 2 → ((misuse false e o).1 ∧ ¬ (misuse true e o).1 ↔ e = 1 ∧ o = 1)) := by
  refine ⟨by decide, ?_⟩
  simp; omega

end Talmud.SplitPurchaseOfEtrogAndPomegranate
