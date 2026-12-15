import VerifiedTalmud.Catalog
/-! 97a:11–12. The first flag says the woman he raped is alive, the second that he married her. While she lives a rabbinic prohibition applies, so the mishna speaks of after her death. For these relatives the verse says “taking”, not “lying”: the Torah forbids the relatives only of a woman he married. -/
namespace Talmud.RapeVictimsRelativeAfterHerDeath
open Catalog

def paragraph11 : List String := ["וכל", "היכא", "דאיכא", "איסורא", "מדרבנן", "תני", "נושאין", "לכתחלה", "כי", "תנן", "מתניתין", "לאחר", "מיתה"]
def paragraph12 : List String := ["מנא", "הני", "מילי", "דת\"ר", "בכולן", "נאמר", "שכיבה", "וכאן", "נאמר", "קיחה", "לומר", "לך", "דרך", "ליקוחין", "אסרה", "תורה"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayMarry (victimAlive marriedHer : Bool) : Bool := !marriedHer && !victimAlive

theorem textualCase (m : Bool) :
    ((words.drop 8).take 5 = ["כי", "תנן", "מתניתין", "לאחר", "מיתה"]) ∧
    (mayMarry true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 23).take 6 = ["לומר", "לך", "דרך", "ליקוחין", "אסרה", "תורה"]) ∧
    (mayMarry false m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RapeVictimsRelativeAfterHerDeath
