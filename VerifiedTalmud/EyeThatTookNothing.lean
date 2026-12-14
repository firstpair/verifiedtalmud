import VerifiedTalmud.Catalog
/-! 118b:2–3. The flags record feeding on and enjoying what is not one’s own. Rabbi Abbahu reads this in the blessing of Joseph. The first flag marks a place within sight of Shiloh. The second marks the land of the tribes that hated Joseph. -/
namespace Talmud.EyeThatTookNothing
open Catalog

def paragraph2 : List String := ["רבי", "אבהו", "אמר", "אמר", "קרא", "(בראשית", "מט,", "כב)", "בן", "פרת", "יוסף", "בן", "פרת", "עלי", "עין", "עין", "שלא", "רצתה", "לזון", "וליהנות", "מדבר", "שאינו", "שלו", "תזכה", "ותאכל", "כמלא", "עיניה"]
def paragraph3 : List String := ["רבי", "יוסי", "ברבי", "חנינא", "אמר", "(דברים", "לג,", "טז)", "ורצון", "שוכני", "סנה", "עין", "שלא", "רצתה", "ליהנות", "מדבר", "שאינו", "שלו", "תזכה", "ותאכל", "בין", "השנואין"]

def words : List String := paragraph2 ++ paragraph3
abbrev restrained (fed enjoyed : Bool) := !fed && !enjoyed
abbrev eatenAbroad (withinSight otherTribeLand : Bool) := withinSight && otherTribeLand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 3 = ["רבי", "אבהו", "אמר"]) else
  if p = «joseph» then decide ((words.drop 9).take 2 = ["פרת", "יוסף"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 27).take 4 = ["רבי", "יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase (f e : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «joseph» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 15).take 12 = ["עין", "שלא", "רצתה", "לזון", "וליהנות", "מדבר", "שאינו", "שלו", "תזכה", "ותאכל", "כמלא", "עיניה"]) ∧
    (restrained f e = true ↔ f = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases e <;> decide

theorem consequence (s o : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «joseph» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 45).take 4 = ["תזכה", "ותאכל", "בין", "השנואין"]) ∧
    (eatenAbroad s o = true ↔ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.EyeThatTookNothing
