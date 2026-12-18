import VerifiedTalmud.Catalog
/-! 15b:24–25. Compare the consequences highlighted by the two readings. The question about the second verse leads into Rava’s explanation. The two possibilities belong to a single account of speech. The model makes no prediction about any particular speaker. -/
namespace Talmud.RavaAndTheTwoPossibilitiesOfSpeech
open Catalog

def paragraph24 : List String := ["וכי", "מאחר", "דכתיב", "שתו", "בשמים", "פיהם", "חץ", "שחוט", "לשונם", "למה", "לי", "הא", "קמשמע", "לן", "דקטיל", "כחץ"]
def paragraph25 : List String := ["וכי", "מאחר", "דכתיב", "חץ", "שחוט", "לשונם", "מות", "וחיים", "ביד", "לשון", "למה", "לי", "לכדרבא", "דאמר", "רבא", "בעי", "חיים", "בלישניה", "דבעי", "מיתה", "בלישניה"]

def words : List String := paragraph24 ++ paragraph25
inductive Effect1231 where
  | life | death
  deriving DecidableEq
open Effect1231
abbrev arrow1231 := [death]
abbrev speech1231 := [life,death]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 30).take 1 = ["רבא"]) else
  false

theorem textualCase (e : Effect1231) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 10 = ["חץ", "שחוט", "לשונם", "למה", "לי", "הא", "קמשמע", "לן", "דקטיל", "כחץ"] ∧
     (words.drop 22).take 6 = ["מות", "וחיים", "ביד", "לשון", "למה", "לי"]) ∧
    ((e ∈ speech1231 ∧ e ∉ arrow1231) ↔ e = life) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 29).take 8 = ["דאמר", "רבא", "בעי", "חיים", "בלישניה", "דבעי", "מיתה", "בלישניה"]) ∧
    (death ∈ speech1231 ∧ life ∈ speech1231 ∧ arrow1231 ⊆ speech1231) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  intro e _
  cases e <;> decide

end Talmud.RavaAndTheTwoPossibilitiesOfSpeech
