import VerifiedTalmud.Catalog
/-! 33a:11–12. The first flag selects Rabbi’s view, the second says all ten are present. Rabbi lets him cancel before one alone; Rabban Shimon ben Gamliel only with all of them present. He is taken as Rabban Shimon ben Gamliel II, Rabbi’s father and disputant. The first flag says part of the testimony was voided, the second selects Rabbi’s view. Rabbi holds that testimony partly voided is wholly voided, so cancelling before one cancels all. -/
namespace Talmud.CancellingTheTenScribes
open Catalog

def paragraph11 : List String := ["ת\"ר", "אמר", "לעשרה", "כתבו", "גט", "לאשתי", "יכול", "לבטל", "זה", "שלא", "בפני", "זה", "דברי", "רבי", "רשב\"ג", "אומר", "אינו", "יכול", "לבטל", "אלא", "זה", "בפני", "זה"]
def paragraph12 : List String := ["במאי", "קמיפלגי", "בעדות", "שבטלה", "מקצתה", "בטלה", "כולה", "קמיפלגי", "רבי", "סבר", "עדות", "שבטלה", "מקצתה"]

def words : List String := paragraph11 ++ paragraph12
abbrev canCancelApart (rabbiView allPresent : Bool) := rabbiView || allPresent
abbrev wholeVoid (partVoid rabbiView : Bool) := partVoid && rabbiView

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 14).take 5 = ["רשב\"ג", "אומר", "אינו", "יכול", "לבטל"]) else
  if p = «rabi» then decide ((words.drop 31).take 3 = ["רבי", "סבר", "עדות"]) else
  false

theorem textualCase (r a : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 6 = ["יכול", "לבטל", "זה", "שלא", "בפני", "זה"]) ∧
    (canCancelApart r a = true ↔ r = true ∨ a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem consequence (p r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 25).take 5 = ["בעדות", "שבטלה", "מקצתה", "בטלה", "כולה"]) ∧
    (wholeVoid p r = true ↔ p = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.CancellingTheTenScribes
