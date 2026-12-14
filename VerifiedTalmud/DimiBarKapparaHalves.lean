import VerifiedTalmud.Catalog
/-! 31a:9–10. Each entry denotes half an olive. The sequences reverse order but each contains a full olive for time and a half for place. Compare prefixes by length. Only in Ravin’s account does the time quantity reach two half units before all three entries are included. -/
namespace Talmud.DimiBarKapparaHalves
open Catalog

def paragraph9 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "חצי", "זית", "חוץ", "למקומו", "וחצי", "זית", "חוץ", "לזמנו", "וחצי", "זית", "חוץ", "לזמנו", "תני", "בר", "קפרא", "פיגול", "אין", "חצי", "זית", "מועיל", "במקום", "כזית"]
def paragraph10 : List String := ["כי", "אתא", "רבין", "אמר", "חצי", "זית", "חוץ", "לזמנו", "וחצי", "זית", "חוץ", "לזמנו", "וחצי", "זית", "חוץ", "למקומו", "תני", "בר", "קפרא", "פיגול", "אין", "חצי", "זית", "מועיל", "במקום", "כזית"]

def words : List String := paragraph9 ++ paragraph10
inductive Intent where
 | place | time
 deriving DecidableEq
def dimi : List Intent := [.place,.time,.time]
def ravin : List Intent := [.time,.time,.place]

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 3).take 1 = ["דימי"]) else
  if p = «bar-kappara» then decide ((words.drop 19).take 1 = ["קפרא"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 0).take 5 = ["כי", "אתא", "רב", "דימי", "אמר"] ∧
     (words.drop 27).take 4 = ["כי", "אתא", "רבין", "אמר"] ∧
     (words.drop 17).take 4 = ["תני", "בר", "קפרא", "פיגול"]) ∧
    (dimi.reverse = ravin ∧ dimi.count .time = 2 ∧ ravin.count .time = 2 ∧ dimi.count .place = 1 ∧ ravin.count .place = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 5).take 8 = ["חצי", "זית", "חוץ", "למקומו", "וחצי", "זית", "חוץ", "לזמנו"] ∧
     (words.drop 21).take 6 = ["אין", "חצי", "זית", "מועיל", "במקום", "כזית"]) ∧
    (((dimi.take n).count .time = 2 ↔ 3 ≤ n) ∧ ((ravin.take n).count .time = 2 ↔ 2 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  match n with
  | 0 | 1 | 2 => decide
  | k+3 => simp [dimi, ravin, List.take, List.count]

end Talmud.DimiBarKapparaHalves
