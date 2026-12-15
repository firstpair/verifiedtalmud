import VerifiedTalmud.Catalog
/-! 63b:8–9. The first flag marks the case of the bread, the second Reish Lakish’s view. Bread is sanctified only inside the courtyard, so one might say that even Rabbi Yoḥanan requires it to be nearby. For leaven, a prohibition applies wherever it is, so one might say that Reish Lakish too does not require it nearby: the requirement then rests only on his view. Both disputes are needed. -/
namespace Talmud.NearbyForBreadOrForLeaven
open Catalog

def paragraph8 : List String := ["אבל", "לענין", "מקדש", "לחם", "לא", "קדיש", "אלא", "בפנים", "אימא", "מודה", "ליה", "לר\"ש", "בן", "לקיש", "דבעינן", "על", "בסמוך", "דאי", "איתיה", "גואי", "קדיש", "אי", "לא", "לא", "קדיש", "מידי", "דהוה", "אכלי", "שרת", "צריכא"]
def paragraph9 : List String := ["ואי", "אשמעינן", "לענין", "מקדש", "לחם", "ה\"א", "בהך", "קאמר", "ר\"ש", "בן", "לקיש", "דבעינן", "על", "בסמוך", "דאי", "איתיה", "גואי", "קדיש", "אי", "לא", "לא", "קדיש", "אבל", "לענין", "חמץ", "מודה", "ליה", "לרבי", "יוחנן", "דלא", "בעינן", "על", "בסמוך", "דאיסורא", "הוא", "וכל", "היכא", "דאיתיה", "איתיה", "צריכא"]

def words : List String := paragraph8 ++ paragraph9
abbrev requiresNear (bread reishView : Bool) : Bool := reishView || bread

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 57).take 2 = ["לרבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 38).take 3 = ["ר\"ש", "בן", "לקיש"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 4 = ["לא", "קדיש", "אלא", "בפנים"]) ∧
    (requiresNear true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 65).take 4 = ["וכל", "היכא", "דאיתיה", "איתיה"]) ∧
    (requiresNear false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.NearbyForBreadOrForLeaven
