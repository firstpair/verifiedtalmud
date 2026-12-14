import VerifiedTalmud.Catalog
/-! 60b:10. The first flag marks a woman fit for intercourse, the second one who actually had it. The verse depends on fitness alone. The young girls who were spared are those not fit for intercourse; the baraita reads the verse as speaking of fitness. -/
namespace Talmud.WomanFitForIntercourseInMidian
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "וכל", "אשה", "יודעת", "איש", "בראויה", "ליבעל", "הכתוב", "מדבר", "אתה", "אומר", "בראויה", "ליבעל", "או", "אינו", "אלא", "נבעלה", "ממש", "כשהוא", "אומר", "וכל", "הטף", "בנשים", "אשר", "לא", "ידעו", "משכב", "זכר", "הוי", "אומר", "בראויה", "ליבעל", "הכתוב", "מדבר"]

abbrev counts (fit hadIntercourse : Bool) : Bool := fit

theorem textualCase (f h : Bool) :
    ((words.drop 7).take 4 = ["בראויה", "ליבעל", "הכתוב", "מדבר"]) ∧
    (counts f h = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence  :
    ((words.drop 22).take 8 = ["וכל", "הטף", "בנשים", "אשר", "לא", "ידעו", "משכב", "זכר"]) ∧
    (counts false true = false ∧ counts true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomanFitForIntercourseInMidian
