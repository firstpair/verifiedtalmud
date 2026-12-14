import VerifiedTalmud.Catalog
/-! 15b:3–4. He takes dust from under the marble tablet. The second flag says it can be seen on the water. The word vessel appears in both passages. The leper’s vessel is earthenware and new. -/
namespace Talmud.NewEarthenVesselForSota
open Catalog

def paragraph3 : List String := ["נכנס", "להיכל", "ופנה", "לימינו", "ומקום", "היה", "שם", "אמה", "על", "אמה", "וטבלא", "של", "שיש", "וטבעת", "היתה", "קבועה", "בה", "כשהוא", "מגביה", "ונוטל", "עפר", "מתחתיה", "ונותן", "כדי", "שיראה", "על", "המים", "שנאמר", "(במדבר", "ה,", "יז)", "ומן", "העפר", "אשר", "יהיה", "בקרקע", "המשכן", "יקח", "הכהן", "ונתן", "אל", "המים"]
def paragraph4 : List String := ["גמ׳", "תנא", "פילי", "של", "חרס", "חדשה", "דברי", "רבי", "ישמעאל", "מאי", "טעמא", "דרבי", "ישמעאל", "גמר", "כלי", "כלי", "ממצורע", "מה", "להלן", "חרס", "חדשה", "אף", "כאן", "חרס", "חדשה"]

def words : List String := paragraph3 ++ paragraph4
abbrev dustGiven (taken visibleOnWater : Bool) := taken && visibleOnWater
abbrev vesselFit (earthenware isNew : Bool) := earthenware && isNew

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 48).take 3 = ["דברי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 22).take 5 = ["ונותן", "כדי", "שיראה", "על", "המים"]) ∧
    (dustGiven true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (e n : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 59).take 8 = ["מה", "להלן", "חרס", "חדשה", "אף", "כאן", "חרס", "חדשה"]) ∧
    (vesselFit e n = true ↔ (e = true ∧ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases n <;> decide

end Talmud.NewEarthenVesselForSota
