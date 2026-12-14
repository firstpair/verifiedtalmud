import VerifiedTalmud.Catalog
/-! 4a:9–10. The first clause is applied to the son of Mesha king of Moab, who is not himself named. Each clause receives one case. -/
namespace Talmud.ThreeThingsNotCommanded
open Catalog

def paragraph9 : List String := ["וכתיב", "(ירמיהו", "יט,", "ה)", "אשר", "לא", "צויתי", "ולא", "דברתי", "ולא", "עלתה", "על", "לבי"]
def paragraph10 : List String := ["אשר", "לא", "צויתי", "זה", "בנו", "של", "מישע", "מלך", "מואב", "שנאמר", "(מלכים", "ב", "ג,", "כז)", "ויקח", "את", "בנו", "הבכור", "אשר", "ימלך", "תחתיו", "ויעלהו", "עולה", "ולא", "דברתי", "זה", "יפתח", "ולא", "עלתה", "על", "לבי", "זה", "יצחק", "בן", "אברהם"]

def words : List String := paragraph9 ++ paragraph10
abbrev clauseAbout (n : Nat) : Option Person := if n = 2 then some «yiftach» else if n = 3 then some «isaac» else none
abbrev clauses : List String := ["לא צויתי", "ולא דברתי", "ולא עלתה על לבי"]

def inPassage (p : Person) : Bool :=
  if p = «meisha» then decide ((words.drop 19).take 1 = ["מישע"]) else
  if p = «yiftach» then decide ((words.drop 39).take 1 = ["יפתח"]) else
  if p = «isaac» then decide ((words.drop 45).take 1 = ["יצחק"]) else
  if p = «abraham» then decide ((words.drop 47).take 1 = ["אברהם"]) else
  false

theorem textualCase  :
    (inPassage «meisha» = true ∧
     inPassage «yiftach» = true ∧
     inPassage «isaac» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 36).take 12 = ["ולא", "דברתי", "זה", "יפתח", "ולא", "עלתה", "על", "לבי", "זה", "יצחק", "בן", "אברהם"]) ∧
    (clauseAbout 2 = some «yiftach» ∧ clauseAbout 3 = some «isaac») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «meisha» = true ∧
     inPassage «yiftach» = true ∧
     inPassage «isaac» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 4).take 9 = ["אשר", "לא", "צויתי", "ולא", "דברתי", "ולא", "עלתה", "על", "לבי"]) ∧
    (clauses.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeThingsNotCommanded
