import VerifiedTalmud.Catalog
/-! 48a:15–18. In the defective festival offering case fix performance and compare prior permission with the stated Shabbat consequence for evening. Within the proposed same-matter justification the reply additionally requires a gain on Shabbat itself. -/
namespace Talmud.TheEveningBenefitOfFestivalLambs
open Catalog

def paragraph15 : List String := ["ובחדא", "מילתא", "מי", "אמר", "והא", "תניא", "כבשי", "עצרת", "ששחטן", "שלא", "לשמן", "או", "ששחטן", "בין", "לפני", "זמנן", "בין", "לאחר", "זמנן", "הדם", "יזרק", "והבשר", "יאכל"]
def paragraph16 : List String := ["ואם", "היתה", "שבת", "לא", "יזרוק", "ואם", "זרק", "הורצה", "להקטיר", "אימורין", "לערב"]
def paragraph17 : List String := ["ואמאי", "לימא", "עמוד", "חטא", "בשביל", "שתזכה"]
def paragraph18 : List String := ["עמוד", "חטא", "בשבת", "כדי", "שתזכה", "בשבת", "אמרינן", "עמוד", "חטא", "בשבת", "כדי", "שתזכה", "בחול", "לא", "אמרינן"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev initially (sabbath : Bool) := !sabbath
abbrev evening (sabbath performed : Bool) := sabbath && performed
abbrev urged (sameMatter sameDay : Bool) := sameMatter && sameDay

theorem textualCase (s : Bool) :
    ((words.drop 19).take 4 = ["הדם", "יזרק", "והבשר", "יאכל"] ∧
     (words.drop 23).take 11 = ["ואם", "היתה", "שבת", "לא", "יזרוק", "ואם", "זרק", "הורצה", "להקטיר", "אימורין", "לערב"]) ∧
    ((initially s = false ∧ evening s true = true) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    ((words.drop 34).take 6 = ["ואמאי", "לימא", "עמוד", "חטא", "בשביל", "שתזכה"] ∧
     (words.drop 47).take 8 = ["עמוד", "חטא", "בשבת", "כדי", "שתזכה", "בחול", "לא", "אמרינן"]) ∧
    (urged m true ≠ urged m false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheEveningBenefitOfFestivalLambs
