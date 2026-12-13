import VerifiedTalmud.Catalog
/-! 87a:12. Sarah remains at the end of each phrase. The verb and plural noun exchange positions after the interrogative. Rabbi Levi’s response follows both mentions of Sarah. The feast then precedes the reported objections. -/
namespace Talmud.SarahPluralQuestion
open Catalog

def words : List String := ["(בראשית", "כא,", "ז)", "ותאמר", "מי", "מלל", "לאברהם", "הניקה", "בנים", "שרה", "כמה", "בנים", "הניקה", "שרה", "אמר", "רבי", "לוי", "אותו", "היום", "שגמל", "אברהם", "את", "יצחק", "בנו", "עשה", "סעודה", "גדולה", "היו", "כל", "אומות", "העולם", "מרננים", "ואומרים", "ראיתם", "זקן", "וזקנה", "שהביאו", "אסופי", "מן", "השוק", "ואומרים", "בנינו", "הוא", "ולא", "עוד", "אלא", "שעושין", "משתה", "גדול", "להעמיד", "דבריהם"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 9).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «sarah» then decide ((words.drop 9).take 1 = ["שרה"]) else
  if p = «rabbi-levi» then decide ((words.drop 16).take 1 = ["לוי"]) else
  if p = «abraham» then decide ((words.drop 20).take 1 = ["אברהם"]) else
  if p = «isaac» then decide ((words.drop 22).take 1 = ["יצחק"]) else
  false

theorem textualCase  :
    (inPassage «sarah» = true ∧
     inPassage «rabbi-levi» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 7).take 3 = ["הניקה", "בנים", "שרה"] ∧
     (words.drop 10).take 4 = ["כמה", "בנים", "הניקה", "שרה"]) ∧
    (hits.length = 2 ∧ hits.headD 0 = 7 + 2 ∧ hits.getLast?.getD 0 = 10 + 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «sarah» = true ∧
     inPassage «rabbi-levi» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 14).take 3 = ["אמר", "רבי", "לוי"] ∧
     (words.drop 19).take 5 = ["שגמל", "אברהם", "את", "יצחק", "בנו"] ∧
     (words.drop 27).take 5 = ["היו", "כל", "אומות", "העולם", "מרננים"]) ∧
    (hits.getLast?.getD 0 + 1 = 14 ∧ 14 < 19 ∧ 24 < 27) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SarahPluralQuestion
