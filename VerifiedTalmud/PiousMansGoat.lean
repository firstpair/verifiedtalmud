import VerifiedTalmud.Catalog
/-! 80a:4–5. Warm milk. An armed robber here. -/
namespace Talmud.PiousMansGoat
open Catalog

def paragraph4 : List String := ["ת\"ר", "מעשה", "בחסיד", "אחד", "שהיה", "גונח", "מלבו", "ושאלו", "לרופאים", "ואמרו", "אין", "לו", "תקנה", "עד", "שינק", "חלב", "רותח", "משחרית", "לשחרית", "והביאו", "לו", "עז", "וקשרו", "לו", "בכרעי", "המטה", "והיה", "יונק", "ממנה", "משחרית", "לשחרית"]
def paragraph5 : List String := ["לימים", "נכנסו", "חביריו", "לבקרו", "כיון", "שראו", "אותה", "העז", "קשורה", "בכרעי", "המטה", "חזרו", "לאחוריהם", "ואמרו", "לסטים", "מזויין", "בביתו", "של", "זה", "ואנו", "נכנסין", "אצלו"]

def words : List String := paragraph4 ++ paragraph5
abbrev goat4337 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 7 = ["אין", "לו", "תקנה", "עד", "שינק", "חלב", "רותח"]) ∧
    (goat4337 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 5 = ["לסטים", "מזויין", "בביתו", "של", "זה"]) ∧
    (goat4337 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiousMansGoat
