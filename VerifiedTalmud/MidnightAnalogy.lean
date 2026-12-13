import VerifiedTalmud.Catalog
/-! 57b:7–8. Preserve the two editorial additions in the cited teaching. -/
namespace Talmud.MidnightAnalogy
open Catalog

def words : List String := ["הפסח", "אינו", "נאכל:", "מאן", "תנא", "אמר", "רב", "יוסף", "רבי", "אלעזר", "בן", "עזריה", "היא", "דתניא", "רבי", "אלעזר", "[בן", "עזריה]", "אומר", "נאמר", "כאן", "(שמות", "יב,", "ח)", "בלילה", "[הזה]", "ונאמר", "להלן", "(שמות", "יב,", "יב)", "ועברתי", "בארץ", "מצרים", "בלילה", "הזה"]
def endings : List String := ["מה", "להלן", "עד", "חצות", "אף", "כאן", "עד", "חצות"]

def limits (p q : Person) := if (p,q) = («rav-yosef-b-chiyya»,«rabbi-elazar-b-azaryah») then [(endings.drop 2).take 2,endings.drop 6] else []
theorem transfer : limits «rav-yosef-b-chiyya» «rabbi-elazar-b-azaryah» = [["עד","חצות"],["עד","חצות"]] ∧
    words[24]? = words[34]? ∧ words[25]? ≠ words[35]? := by decide
theorem supplement : (words.drop 10).take 2 = ["בן","עזריה"] ∧
    (words.drop 16).take 2 = ["[בן","עזריה]"] ∧ words[25]? = some "[הזה]" ∧
    (limits «rav-yosef-b-chiyya» «rabbi-elazar-b-azaryah»).length = 2 := by decide

end Talmud.MidnightAnalogy
