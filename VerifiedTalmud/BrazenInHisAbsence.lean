import VerifiedTalmud.Catalog
/-! 23a:10–11. The first flag marks a claim made in his presence. Rav Hamnuna, of whom there are several bearers, is not linked. The second flag carries the disputed premise that a woman is brazen when her husband is absent. -/
namespace Talmud.BrazenInHisAbsence
open Catalog

def paragraph10 : List String := ["לימא", "בדרב", "המנונא", "קמיפלגי", "דמאן", "דמתני", "לה", "ארישא", "אית", "ליה", "דרב", "המנונא", "ומאן", "דמתני", "לה", "אסיפא", "לית", "ליה", "דרב", "המנונא"]
def paragraph11 : List String := ["לא", "דכולי", "עלמא", "אית", "להו", "דרב", "המנונא", "והכא", "בהא", "קמיפלגי", "דמר", "סבר", "כי", "איתמר", "דרב", "המנונא", "בפניו", "אבל", "שלא", "בפניו", "מעיזה", "ומר", "סבר", "שלא", "בפניו", "נמי", "אינה", "מעיזה:"]

def words : List String := paragraph10 ++ paragraph11
abbrev believed (present brazenWhenAbsent : Bool) := present || !brazenWhenAbsent

theorem textualCase (b : Bool) :
    ((words.drop 0).take 4 = ["לימא", "בדרב", "המנונא", "קמיפלגי"]) ∧
    (believed true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 36).take 5 = ["בפניו", "אבל", "שלא", "בפניו", "מעיזה"]) ∧
    (believed false b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BrazenInHisAbsence
