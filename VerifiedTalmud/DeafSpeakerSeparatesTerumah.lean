import VerifiedTalmud.Catalog
/-! 15a:11–12. The flags mark that he speaks and that he hears. The flag marks an act already done. -/
namespace Talmud.DeafSpeakerSeparatesTerumah
open Catalog

def paragraph11 : List String := ["תנן", "התם", "חרש", "המדבר", "ואינו", "שומע", "לא", "יתרום", "ואם", "תרם", "תרומתו", "תרומה"]
def paragraph12 : List String := ["מאן", "תנא", "חרש", "המדבר", "ואינו", "שומע", "דיעבד", "אין", "לכתחלה", "לא"]

def words : List String := paragraph11 ++ paragraph12
abbrev deafSpeaker (speaks hears : Bool) := speaks && !hears
abbrev acceptable (afterTheFact : Bool) := afterTheFact

theorem textualCase (s h : Bool) :
    ((words.drop 2).take 4 = ["חרש", "המדבר", "ואינו", "שומע"]) ∧
    (deafSpeaker s h = true ↔ s = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem consequence (a : Bool) :
    ((words.drop 18).take 4 = ["דיעבד", "אין", "לכתחלה", "לא"]) ∧
    (acceptable a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DeafSpeakerSeparatesTerumah
