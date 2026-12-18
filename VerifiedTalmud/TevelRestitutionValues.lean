import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 84b:9. Rabbi and Rabbi Yose son of Rabbi Judah differ over full untithed value versus only its ordinary component.
MODEL: Write total value as ordinary plus an assessed residual for gifts. This bookkeeping comparison leaves the ensuing proposed explanation open.
-/
namespace Talmud.TevelRestitutionValues
open Catalog

def test (v : Person) (o g p : Nat) := v=«rabi» ∧ p=o+g ∨ v=«rabbi-yose-b-yehudah» ∧ p=o

def attribution9 : List String := ["אמר", "רב", "הושעיא", "לא", "קשיא", "הא", "רבי", "והא", "ר'", "יוסי", "ב\"ר", "יהודה", "דתניא", "הגונב", "טבלו", "של", "חבירו", "ואכלו", "משלם", "לו", "דמי", "טבלו", "דברי", "רבי", "רבי", "יוסי", "בר\"י", "אומר", "אינו", "משלם", "אלא", "דמי", "חולין", "שבו", "מאי", "לאו", "בהא", "קמיפלגי"]

def participant (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((attribution9.drop 0).take 3 = ["אמר", "רב", "הושעיא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution9.drop 10).take 2 = ["ב\"ר", "יהודה"]) else
  false

theorem criterion (o g x y : Nat) (h : test «rabi» o g x) (q : test «rabbi-yose-b-yehudah» o g y) :
    (participant «rav-hoshaya» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (x-y=g ∧ y≤x) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabi»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (o g p : Nat) (h : test «rabi» o g p) :
    (participant «rav-hoshaya» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (test «rabbi-yose-b-yehudah» o g p ↔ g=0) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabi»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.TevelRestitutionValues
