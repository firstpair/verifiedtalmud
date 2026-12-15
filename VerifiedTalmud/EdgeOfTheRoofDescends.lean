import VerifiedTalmud.Catalog
/-! 18b:1–2. The flags mark that we follow Abaye and that the roof’s edge can count as descending to seal the side. Rava does not apply the rule, so the sukka is fit only under Abaye’s view. The flags mark that we follow Abaye and that the middle wall was removed. Abaye concedes that then the sukka is like an open alley and unfit; otherwise it is fit under his view. -/
namespace Talmud.EdgeOfTheRoofDescends
open Catalog

def paragraph1 : List String := ["אמרינן", "פי", "תקרה", "יורד", "וסותם", "רבא", "אמר", "פסולה", "לא", "אמרינן", "פי", "תקרה", "יורד", "וסותם"]
def paragraph2 : List String := ["אמר", "ליה", "רבא", "לאביי", "לדידך", "דאמרת", "פי", "תקרה", "יורד", "וסותם", "אפילו", "הפחית", "דופן", "אמצעי", "אמר", "ליה", "מודינא", "לך", "בההיא", "דהוה", "ליה", "כמבוי", "המפולש"]

def words : List String := paragraph1 ++ paragraph2
abbrev fitSukka (abayeView edgeDescends : Bool) : Bool := abayeView && edgeDescends
abbrev fitWithoutMiddle (abayeView middleRemoved : Bool) : Bool := abayeView && !middleRemoved

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 17).take 1 = ["לאביי"]) else
  false

theorem textualCase (a e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 6 = ["לא", "אמרינן", "פי", "תקרה", "יורד", "וסותם"]) ∧
    (fitSukka a e = true ↔ a = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

theorem consequence (a m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 30).take 7 = ["מודינא", "לך", "בההיא", "דהוה", "ליה", "כמבוי", "המפולש"]) ∧
    (fitWithoutMiddle a true = false ∧ (fitWithoutMiddle a m = true ↔ a = true ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

end Talmud.EdgeOfTheRoofDescends
