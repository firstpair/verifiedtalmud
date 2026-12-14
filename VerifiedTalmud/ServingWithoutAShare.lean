import VerifiedTalmud.Catalog
/-! 101a:4–5. The first flag records that he receives a share, the second that his absence would cast a flaw on the family. The tradents are numbered in the order of the chain: Abaye, then Rabbi Assi, then Rabbi Yoḥanan. Rav Aḥa bar Ḥanina, who heads the chain, has no catalog entry. -/
namespace Talmud.ServingWithoutAShare
open Catalog

def paragraph4 : List String := ["ועולה", "במשמרו", "וכו':", "וכי", "מאחר", "דאינו", "חולק", "למה", "עולה", "למה", "עולה", "האמר", "בעינא", "דניעביד", "מצוה", "אלא", "עלה", "לא", "קתני", "אלא", "עולה", "בעל", "כרחו"]
def paragraph5 : List String := ["אמר", "רב", "אחא", "בר", "חנינא", "אמר", "אביי", "אמר", "רבי", "אסי", "אמר", "ר'", "יוחנן", "משום", "פגם", "משפחה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev mustServe (getsShare flawIfAbsent : Bool) := getsShare || flawIfAbsent
def tradent (n : Nat) : Person := if n = 0 then «abaye» else if n = 1 then «rabbi-assi» else «rabbi-yochanan-b-napacha»

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 28).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-assi» then decide ((words.drop 31).take 2 = ["רבי", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 2 = ["יוחנן", "משום"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 4 = ["אלא", "עולה", "בעל", "כרחו"]) ∧
    (mustServe false f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 35).take 3 = ["יוחנן", "משום", "פגם"]) ∧
    (tradent 0 = «abaye» ∧ tradent 1 = «rabbi-assi» ∧ tradent 2 = «rabbi-yochanan-b-napacha» ∧ mustServe false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ServingWithoutAShare
