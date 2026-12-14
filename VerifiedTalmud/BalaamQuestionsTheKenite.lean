import VerifiedTalmud.Catalog
/-! 106a:3. Balaam reminds Jethro that both sat in Pharaoh’s counsel to drown the Israelite boys. First flag: present at that counsel; second: fled from it. Jethro, who fled, was rewarded with a place among the mighty. -/
namespace Talmud.BalaamQuestionsTheKenite
open Catalog

def words : List String := ["(במדבר", "כד,", "כא)", "וירא", "את", "הקיני", "וישא", "משלו", "אמר", "לו", "בלעם", "ליתרו", "קיני", "לא", "היית", "עמנו", "באותה", "עצה", "מי", "הושיבך", "אצל", "איתני", "עולם"]

abbrev atCounsel (p : Person) : Bool := decide (p = «yitro») || decide (p = «balaam»)
abbrev seatedWithMighty (atCounselOfEgypt fled : Bool) : Bool := atCounselOfEgypt && fled

def inPassage (p : Person) : Bool :=
  if p = «balaam» then decide ((words.drop 10).take 1 = ["בלעם"]) else
  if p = «yitro» then decide ((words.drop 11).take 1 = ["ליתרו"]) else
  false

theorem textualCase  :
    (inPassage «balaam» = true ∧
     inPassage «yitro» = true ∧
     (words.drop 13).take 5 = ["לא", "היית", "עמנו", "באותה", "עצה"]) ∧
    (atCounsel «yitro» = true ∧ atCounsel «balaam» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «balaam» = true ∧
     inPassage «yitro» = true ∧
     (words.drop 18).take 5 = ["מי", "הושיבך", "אצל", "איתני", "עולם"]) ∧
    (seatedWithMighty true true = true ∧ seatedWithMighty true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BalaamQuestionsTheKenite
