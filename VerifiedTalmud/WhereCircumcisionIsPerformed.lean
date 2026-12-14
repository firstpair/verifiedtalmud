import VerifiedTalmud.Catalog
/-! 108a:10. The flags mark a place that bears fruit, a place that shows male from female, and Rabbi Yoshiya’s view, which uses the analogy of orla. From the verse itself: the place that shows male from female. -/
namespace Talmud.WhereCircumcisionIsPerformed
open Catalog

def words : List String := ["כתנאי", "מניין", "למילה", "שבאותו", "מקום", "נאמר", "כאן", "ערלתו", "ונאמר", "להלן", "ערלתו", "מה", "להלן", "דבר", "שעושה", "פרי", "אף", "כאן", "דבר", "שעושה", "פרי", "דברי", "ר'", "יאשיה", "ר'", "נתן", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "(בראשית", "יז,", "יד)", "וערל", "זכר", "אשר", "לא", "ימול", "את", "בשר", "ערלתו", "מקום", "שניכר", "בין", "זכרות", "לנקבות"]

abbrev validPlace (bearsFruit distinguishesSex yoshiyaView : Bool) := if yoshiyaView then bearsFruit else distinguishesSex

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 23).take 1 = ["יאשיה"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 25).take 4 = ["נתן", "אומר", "אינו", "צריך"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 11).take 5 = ["מה", "להלן", "דבר", "שעושה", "פרי"]) ∧
    (validPlace true d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 43).take 5 = ["מקום", "שניכר", "בין", "זכרות", "לנקבות"]) ∧
    (validPlace f true false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhereCircumcisionIsPerformed
