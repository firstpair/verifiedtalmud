import VerifiedTalmud.Catalog
/-! 7b:4–5. The flags record a second sighting and a first sighting caused by an accident. Take one tradition for Rabbi Yehoshua and more than one for Rabbi Eliezer. -/
namespace Talmud.SecondSightingRetroactive
open Catalog

def paragraph4 : List String := ["ובמה", "אמר", "דיה", "שעתה", "בראייה", "ראשונה", "אבל", "בשניה", "מטמאה", "מעת", "לעת", "ואם", "ראתה", "הראשונה", "מאונס", "אף", "השניה", "דיה", "שעתה"]
def paragraph5 : List String := ["גמ׳", "תניא", "אמר", "לו", "רבי", "אליעזר", "לרבי", "יהושע", "אתה", "לא", "שמעת", "אני", "שמעתי", "אתה", "לא", "שמעת", "אלא", "אחת", "ואני", "שמעתי", "הרבה"]

def words : List String := paragraph4 ++ paragraph5
abbrev retro (second accident : Bool) := second && !accident

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 24).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 25).take 2 = ["לרבי", "יהושע"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 4).take 7 = ["בראייה", "ראשונה", "אבל", "בשניה", "מטמאה", "מעת", "לעת"] ∧
     (words.drop 15).take 4 = ["אף", "השניה", "דיה", "שעתה"]) ∧
    (retro s a = true ↔ s = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 32).take 8 = ["אתה", "לא", "שמעת", "אלא", "אחת", "ואני", "שמעתי", "הרבה"]) ∧
    (a = 1 → 1 < b → a < b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SecondSightingRetroactive
