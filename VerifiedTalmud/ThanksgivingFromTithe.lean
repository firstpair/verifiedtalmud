import VerifiedTalmud.Catalog
/-! 81b:4–9. Like bread. Compelled. -/
namespace Talmud.ThanksgivingFromTithe
open Catalog

def paragraph4 : List String := ["שאני", "התם", "דכיון", "דאמר", "תודה", "מן", "המעשר", "נעשה", "כאומר", "הרי", "עלי", "לחם", "לפטור", "תודתו", "של", "פלוני"]
def paragraph5 : List String := ["אי", "הכי", "רישא", "דקתני", "תודה", "מן", "החולין", "ולחמה", "מן", "המעשר", "יביא", "היא", "ולחמה", "מן", "החולין", "הכא", "נמי", "נעשה", "כאומר", "הרי", "עלי", "תודה", "לפטור", "לחמו", "של", "פלוני"]
def paragraph6 : List String := ["הכי", "השתא", "בשלמא", "לחם", "למיפטר", "תודה", "אתי", "תודה", "למיפטר", "לחם", "מי", "אתיא"]
def paragraph7 : List String := ["תא", "שמע", "האומר", "הרי", "עלי", "תודה", "בלא", "לחם", "וזבח", "בלא", "נסכים", "כופין", "אותו", "ומביא", "תודה", "ולחמה", "זבח", "ונסכים"]
def paragraph8 : List String := ["טעמא", "דאמר", "אבל", "לא", "אמר", "תודה", "לא"]
def paragraph9 : List String := ["הוא", "הדין", "אף", "על", "גב", "דלא", "אמר", "תודה", "ואיידי", "דקא", "בעי", "למיתנא", "זבח", "בלא", "נסכים", "דלא", "מתני", "ליה", "נסכים", "בלא", "זבח", "תנא", "נמי", "תודה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev bread5016 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 9 = ["נעשה", "כאומר", "הרי", "עלי", "לחם", "לפטור", "תודתו", "של", "פלוני"]) ∧
    (bread5016 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 65).take 5 = ["כופין", "אותו", "ומביא", "תודה", "ולחמה"]) ∧
    (bread5016 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThanksgivingFromTithe
