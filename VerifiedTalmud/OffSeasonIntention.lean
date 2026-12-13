import VerifiedTalmud.Catalog
/-! 60b:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.OffSeasonIntention
open Catalog

def words : List String := ["מאי", "הוי", "עלה", "אמר", "רבא", "פסח", "ששחטו", "בשאר", "ימות", "השנה", "לשמו", "ושלא", "לשמו", "כשר", "דהא", "סתמו", "לשמו", "קאי", "ואפילו", "הכי", "כי", "שחיט", "ליה", "שלא", "לשמו", "כשר"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem mixed :
    witness «rava» = [4] ∧
    atWords ["בשאר", "ימות", "השנה"] = [7] ∧
    atWords ["לשמו", "ושלא", "לשמו", "כשר"] = [10] := by decide

theorem defaultIntention :
    witness «rava» = [4] ∧
    atWords ["כשר"] = [13, 25] ∧
    atWords ["סתמו", "לשמו", "קאי"] = [15] ∧
    atWords ["שלא", "לשמו", "כשר"] = [23] := by decide

end Talmud.OffSeasonIntention
