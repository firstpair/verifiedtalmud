import VerifiedTalmud.Catalog
/-! 99a:17. The flags say whether one denies the Torah is from Heaven and whether one is an Epicurean. Despising the word of the Lord is read as the Epicurean, who is also excluded. -/
namespace Talmud.DespisingTheWord
open Catalog

def words : List String := ["והאומר", "אין", "תורה", "מן", "השמים", "וכו':", "תנו", "רבנן", "(במדבר", "טו,", "לא)", "כי", "דבר", "ה'", "בזה", "ומצותו", "הפר", "הכרת", "תכרת", "זה", "האומר", "אין", "תורה", "מן", "השמים", "ד\"א", "כי", "דבר", "ה'", "בזה", "זה", "אפיקורוס"]

abbrev noShare2354 (deniesHeaven epicurean : Bool) : Bool := deniesHeaven || epicurean

theorem textualCase (e : Bool) :
    ((words.drop 17).take 8 = ["הכרת", "תכרת", "זה", "האומר", "אין", "תורה", "מן", "השמים"]) ∧
    (noShare2354 true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Bool) :
    ((words.drop 25).take 3 = ["ד\"א", "כי", "דבר"]) ∧
    (noShare2354 d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DespisingTheWord
