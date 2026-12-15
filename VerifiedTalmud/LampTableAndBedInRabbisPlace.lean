import VerifiedTalmud.Catalog
/-! 103a:29–30. The flags say a lamp is lit, a table set and a bed made; all three were to be kept, because he came home every Sabbath eve. The flag says the neighbor had heard he was there; after that he did not come again, so as not to cast aspersions on earlier righteous men. -/
namespace Talmud.LampTableAndBedInRabbisPlace
open Catalog

def paragraph29 : List String := ["נר", "יהא", "דלוק", "במקומו", "שולחן", "יהא", "ערוך", "במקומו", "מטה", "תהא", "מוצעת", "במקומה:", "מאי", "טעמא", "כל", "בי", "שמשי", "הוה", "אתי", "לביתיה"]
def paragraph30 : List String := ["ההוא", "בי", "שמשא", "אתאי", "שבבתא", "קא", "קריה", "אבבא", "אמרה", "אמתיה", "שתיקו", "דרבי", "יתיב", "כיון", "דשמע", "שוב", "לא", "אתא", "שלא", "להוציא", "לעז", "על", "צדיקים", "הראשונים:"]

def words : List String := paragraph29 ++ paragraph30
abbrev keptReady (lamp table bed : Bool) : Bool := lamp && table && bed
abbrev cameHome (p : Person) (exposed : Bool) : Bool := decide (p = «rabi») && !exposed

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 31).take 1 = ["דרבי"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 12 = ["נר", "יהא", "דלוק", "במקומו", "שולחן", "יהא", "ערוך", "במקומו", "מטה", "תהא", "מוצעת", "במקומה:"]) ∧
    (keptReady a b c = true ↔ (a = true ∧ b = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 33).take 5 = ["כיון", "דשמע", "שוב", "לא", "אתא"]) ∧
    (cameHome «rabi» b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.LampTableAndBedInRabbisPlace
