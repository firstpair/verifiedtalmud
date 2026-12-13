import VerifiedTalmud.Catalog
/-! 40a:9. Only the second naming is unprefixed. It follows the objection marker and precedes the contrast between smell and taste. This is a reading of the ancient wording. The contrast uses two equal-length clauses with identical first words and different second words. The anecdote about Yirmeya follows immediately. -/
namespace Talmud.HamaAndTheTwoAspectsOfBlackCumin
open Catalog

def words : List String := ["א\"ר", "חמא", "ברבי", "חנינא", "הרגיל", "בקצח", "אינו", "בא", "לידי", "כאב", "לב", "מיתיבי", "רשב\"ג", "אומר", "קצח", "אחד", "מששים", "סמני", "המות", "הוא", "והישן", "למזרח", "גרנו", "דמו", "בראשו", "לא", "קשיא", "הא", "בריחו", "הא", "בטעמו", "אימיה", "דרבי", "ירמיה", "אפיא", "ליה", "ריפתא", "ומדבקא", "ליה", "ומקלפא", "ליה:"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 14).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 1).take 3 = ["חמא", "ברבי", "חנינא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 12).take 1 = ["רשב\"ג"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 32).take 2 = ["דרבי", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 4).take 2 = ["הרגיל", "בקצח"] ∧
     (words.drop 14).take 3 = ["קצח", "אחד", "מששים"] ∧
     (words.drop 25).take 6 = ["לא", "קשיא", "הא", "בריחו", "הא", "בטעמו"]) ∧
    (hits = [14] ∧ 11 < hits.headD 0 ∧ hits.headD 0 < 25) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 27).take 4 = ["הא", "בריחו", "הא", "בטעמו"] ∧
     (words.drop 31).take 3 = ["אימיה", "דרבי", "ירמיה"]) ∧
    (let x := (words.drop 27).take 2; let y := (words.drop 29).take 2; x.head? = y.head? ∧ x[1]? ≠ y[1]? ∧ 27 + 4 = 31) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HamaAndTheTwoAspectsOfBlackCumin
