import VerifiedTalmud.Catalog
/-! 55a:5–6. The first flag selects the analogy to a sister. The second marks a relation through the mother only. The alternative analogy limits the rule to relations through the father. -/
namespace Talmud.SisterOrAuntAnalogy
open Catalog

def paragraph5 : List String := ["אתה", "אומר", "בין", "מן", "האב", "בין", "מן", "האם", "או", "אינו", "אלא", "מן", "האב", "ולא", "מן", "האם", "ודין", "הוא", "חייב", "כאן", "וחייב", "באחותו", "מה", "אחותו", "בין", "מן", "האב", "בין", "מן", "האם", "אף", "כאן", "בין", "מן", "האב", "בין", "מן", "האם"]
def paragraph6 : List String := ["או", "כלך", "לדרך", "זו", "חייב", "כאן", "וחייב", "בדודתו", "מה", "דודתו", "מן", "האב", "ולא", "מן", "האם", "אף", "כאן", "מן", "האב", "ולא", "מן", "האם"]

def words : List String := paragraph5 ++ paragraph6
abbrev covers (fromSister maternal : Bool) := fromSister || !maternal

theorem textualCase (m : Bool) :
    ((words.drop 22).take 16 = ["מה", "אחותו", "בין", "מן", "האב", "בין", "מן", "האם", "אף", "כאן", "בין", "מן", "האב", "בין", "מן", "האם"]) ∧
    (covers true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 46).take 14 = ["מה", "דודתו", "מן", "האב", "ולא", "מן", "האם", "אף", "כאן", "מן", "האב", "ולא", "מן", "האם"]) ∧
    (covers false m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SisterOrAuntAnalogy
