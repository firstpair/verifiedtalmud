import VerifiedTalmud.Catalog
/-! 30b:10–12. The first flag is the view that the penalty applies at once, the second that the enhancement has already come. On the first view the items are forfeit before any enhancement; on the second only once it has come. The first flag says the objection from dung still stands, the second that dung gains value. Dung does not gain value, so it could prove immediacy only while the objection stood; after Rav Naḥman’s resolution it no longer stands. Rav Naḥman is left unnamed: the Hebrew has plain רב נחמן, which the English reads as Rav Naḥman bar Yitzḥak. -/
namespace Talmud.PenaltyBeforeTheDungResolution
open Catalog

def paragraph10 : List String := ["איבעיא", "להו", "לדברי", "האומר", "קנסו", "גופן", "משום", "שבחן", "לאלתר", "קנסינן", "או", "לכי", "מייתי", "שבחא", "קנסינן"]
def paragraph11 : List String := ["ת\"ש", "מדקאיירינן", "גלל"]
def paragraph12 : List String := ["ותסברא", "כי", "איירינן", "גלל", "מיקמי", "דלשני", "רב", "נחמן", "לבתר", "דשני", "רב", "נחמן", "מי", "איכא", "למירמא", "גלל", "כלל"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev penalized (immediate enhanced : Bool) : Bool := immediate || enhanced
abbrev provesImmediate (objectionValid dungEnhances : Bool) : Bool := objectionValid && !dungEnhances

theorem textualCase (i e : Bool) :
    ((words.drop 8).take 7 = ["לאלתר", "קנסינן", "או", "לכי", "מייתי", "שבחא", "קנסינן"]) ∧
    (penalized i e = false ↔ i = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> decide

theorem consequence (d : Bool) :
    ((words.drop 26).take 9 = ["לבתר", "דשני", "רב", "נחמן", "מי", "איכא", "למירמא", "גלל", "כלל"]) ∧
    (provesImmediate false d = false ∧ provesImmediate true false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PenaltyBeforeTheDungResolution
