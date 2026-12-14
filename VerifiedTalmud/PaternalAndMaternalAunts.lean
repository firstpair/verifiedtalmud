import VerifiedTalmud.Catalog
/-! 54b:13–15. The first flag marks kinship through the father, the second through the mother; a sister is forbidden either way. Only a paternal uncle’s wife is forbidden, so the analogy would exclude the maternal side. -/
namespace Talmud.PaternalAndMaternalAunts
open Catalog

def paragraph13 : List String := ["מאי", "דרשא", "דתניא", "(ויקרא", "יח,", "יב)", "ערות", "אחות", "אביך", "לא", "תגלה", "בין", "מן", "האב", "בין", "מן", "האם", "אתה", "אומר", "בין", "מן", "האב", "בין", "מן", "האם", "או", "אינו", "אלא", "מן", "האב", "ולא", "מן", "האם"]
def paragraph14 : List String := ["ודין", "הוא", "חייב", "כאן", "וחייב", "באחותו", "מה", "אחותו", "בין", "מן", "האב", "בין", "מן", "האם", "אף", "כאן", "בין", "מן", "האב", "בין", "מן", "האם"]
def paragraph15 : List String := ["או", "כלך", "לדרך", "זו", "חייב", "כאן", "וחייב", "בדודתו", "מה", "דודתו", "מן", "האב", "ולא", "מן", "האם", "אף", "כאן", "מן", "האב", "ולא", "מן", "האם"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev liableSister (paternal maternal : Bool) := paternal || maternal
abbrev liableUnclesWife (paternal maternal : Bool) := paternal && !maternal

theorem textualCase (p m : Bool) :
    ((words.drop 39).take 8 = ["מה", "אחותו", "בין", "מן", "האב", "בין", "מן", "האם"]) ∧
    (liableSister p m = false ↔ (p = false ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

theorem consequence (p : Bool) :
    ((words.drop 63).take 7 = ["מה", "דודתו", "מן", "האב", "ולא", "מן", "האם"]) ∧
    (liableUnclesWife p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PaternalAndMaternalAunts
