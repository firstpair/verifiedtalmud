import VerifiedTalmud.Catalog
/-! 55a:15–18. The flags mark that the reason given applies and that the object is a living creature. A living creature is killed only for a reason such as great disgrace. The same flags. The reasons apply to living creatures, which the Torah pities; trees are destroyed without them. Rava’s reason is that the animal benefited from the transgression. -/
namespace Talmud.WhyTheAnimalIsStoned
open Catalog

def paragraph15 : List String := ["ישראל", "גופיה", "ליתסר", "מידי", "דהוה", "ארביעה", "אמר", "אביי", "זה", "קלונו", "מרובה", "וזה", "קלונו", "מועט"]
def paragraph16 : List String := ["והרי", "אילנות", "דאין", "קלונן", "מרובה", "ואמרה", "תורה", "השחת", "שרוף", "וכלה", "בבעלי", "חיים", "קאמרינן", "דחס", "רחמנא", "עלייהו"]
def paragraph17 : List String := ["רבא", "אמר", "אמרה", "תורה", "בהמה", "נהנית", "מעבירה", "תיהרג"]
def paragraph18 : List String := ["והרי", "אילנות", "דאין", "נהנין", "מעבירה", "ואמרה", "תורה", "השחת", "שרוף", "וכלה", "בבעלי", "חיים", "קאמרינן", "דחס", "רחמנא", "עלייהו"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev destroyed (reasonApplies living : Bool) : Bool := !living || reasonApplies

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 4 = ["אמר", "אביי", "זה", "קלונו"]) else
  if p = «rava» then decide ((words.drop 30).take 4 = ["רבא", "אמר", "אמרה", "תורה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 6 = ["זה", "קלונו", "מרובה", "וזה", "קלונו", "מועט"]) ∧
    (destroyed b true = b ∧ destroyed false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 6 = ["בבעלי", "חיים", "קאמרינן", "דחס", "רחמנא", "עלייהו"]) ∧
    (destroyed r false = true ∧ (destroyed r true = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WhyTheAnimalIsStoned
