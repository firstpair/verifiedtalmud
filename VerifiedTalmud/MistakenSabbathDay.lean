import VerifiedTalmud.Catalog
/-! 137a:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.MistakenSabbathDay
open Catalog

def words : List String := ["אחד", "למול", "בע\"ש", "ואחד", "למול", "בשבת", "ושכח", "ומל", "את", "של", "ע\"ש", "בשבת", "רבי", "אליעזר", "מחייב", "חטאת", "ורבי", "יהושע", "פוטר:"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-eliezer-b-hyrcanus» then atWords ["רבי", "אליעזר"] else
  if p = «rabbi-yehoshua-b-hananyah» then atWords ["ורבי", "יהושע"] else
  []

theorem premise :
    witness «rabbi-eliezer-b-hyrcanus» = [12] ∧
    witness «rabbi-yehoshua-b-hananyah» = [16] ∧
    atWords ["אחד", "למול", "בע\"ש", "ואחד", "למול", "בשבת"] = [0] ∧
    atWords ["ושכח", "ומל", "את", "של", "ע\"ש", "בשבת"] = [6] := by decide

theorem analysis :
    witness «rabbi-eliezer-b-hyrcanus» = [12] ∧
    witness «rabbi-yehoshua-b-hananyah» = [16] ∧
    atWords ["רבי", "אליעזר", "מחייב", "חטאת"] = [12] ∧
    atWords ["ורבי", "יהושע", "פוטר:"] = [16] := by decide

end Talmud.MistakenSabbathDay
