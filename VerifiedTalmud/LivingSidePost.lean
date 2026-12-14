import VerifiedTalmud.Catalog
/-! 15a:19–20. A true flag means the residents relied on the post. The Gemara rejects limiting the dispute of Abaye and Rava this way. A true flag marks a living creature. The first opinion allows anything. -/
namespace Talmud.LivingSidePost
open Catalog

def paragraph19 : List String := ["לימא", "אביי", "ורבא", "בדלא", "סמכינן", "עליה", "פליגי", "הא", "סמכינן", "עליה", "הוה", "לחי", "לא", "ס\"ד", "דההוא", "ברקא", "דהוה", "בי", "בר", "חבו", "דהוו", "פליגי", "בה", "אביי", "ורבא", "כולי", "שנייהו:"]
def paragraph20 : List String := ["מתני׳", "בכל", "עושין", "לחיין", "אפילו", "בדבר", "שיש", "בו", "רוח", "חיים", "ורבי", "מאיר", "אוסר", "ומטמא", "משום", "גולל"]

def words : List String := paragraph19 ++ paragraph20
abbrev sidePost (reliedOn : Bool) := reliedOn
abbrev meirAllows (living : Bool) := !living

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 2).take 1 = ["ורבא"]) else
  if p = «rabbi-meir» then decide ((words.drop 38).take 1 = ["מאיר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 9 = ["בדלא", "סמכינן", "עליה", "פליגי", "הא", "סמכינן", "עליה", "הוה", "לחי"]) ∧
    (sidePost r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 28).take 12 = ["בכל", "עושין", "לחיין", "אפילו", "בדבר", "שיש", "בו", "רוח", "חיים", "ורבי", "מאיר", "אוסר"]) ∧
    (meirAllows l = false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LivingSidePost
