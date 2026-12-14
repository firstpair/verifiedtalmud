import VerifiedTalmud.Catalog
/-! 63a:21–22. A true flag marks one who performs a commandment as prescribed. The speaker, Rav Ḥinena bar Idi, has no catalog entry. The flags record a decree and its annulment. The saying is attributed to one of two sages and neither is named in Lean. -/
namespace Talmud.CommandmentAndDecree
open Catalog

def paragraph21 : List String := ["א\"ר", "חיננא", "בר", "אידי", "כל", "העושה", "מצוה", "כמאמרה", "אין", "מבשרין", "אותו", "בשורות", "רעות", "שנאמר", "(קהלת", "ח,", "ה)", "שומר", "מצוה", "לא", "ידע", "דבר", "רע"]
def paragraph22 : List String := ["א\"ר", "אסי", "ואיתימא", "ר'", "חנינא", "אפילו", "הקב\"ה", "גוזר", "גזירה", "הוא", "מבטלה", "שנאמר", "(קהלת", "ח,", "ד)", "באשר", "דבר", "מלך", "שלטון", "ומי", "יאמר", "לו", "מה", "תעשה", "וסמיך", "ליה", "שומר", "מצוה", "לא", "ידע", "דבר", "רע"]

def words : List String := paragraph21 ++ paragraph22
abbrev badNews (performs : Bool) := !performs
abbrev stands (decreed annulled : Bool) := decreed && !annulled

theorem textualCase (p : Bool) :
    ((words.drop 4).take 9 = ["כל", "העושה", "מצוה", "כמאמרה", "אין", "מבשרין", "אותו", "בשורות", "רעות"]) ∧
    (badNews p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d a : Bool) :
    ((words.drop 30).take 4 = ["גוזר", "גזירה", "הוא", "מבטלה"]) ∧
    (stands d a = false ↔ d = false ∨ a = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.CommandmentAndDecree
