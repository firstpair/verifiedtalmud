import VerifiedTalmud.Catalog
/-! 9a:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ScholarsSkillsLists
open Catalog

def words : List String := ["ואמר", "רב", "יהודה", "אמר", "רב", "תלמיד", "חכם", "צריך", "שילמוד", "ג'", "דברים", "כתב", "שחיטה", "ומילה", "ורב", "חנניא", "בר", "שלמיא", "משמיה", "דרב", "אמר", "אף", "קשר", "של", "תפילין", "וברכת", "חתנים", "וציצית", "ואידך", "הני", "שכיחן"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yehudah-b-yechezkel» then atWords ["ואמר", "רב", "יהודה"] else
  if p = «rav» then atWords ["אמר", "רב", "תלמיד"] else
  []

theorem premise :
    witness «rav-yehudah-b-yechezkel» = [0] ∧
    witness «rav» = [3] ∧
    atWords ["ג'", "דברים", "כתב", "שחיטה", "ומילה"] = [9] := by decide

theorem analysis :
    witness «rav» = [3] ∧
    atWords ["משמיה", "דרב", "אמר", "אף"] = [18] ∧
    atWords ["קשר", "של", "תפילין", "וברכת", "חתנים", "וציצית"] = [22] := by decide

end Talmud.ScholarsSkillsLists
