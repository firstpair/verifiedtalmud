import VerifiedTalmud.Catalog
/-! 24b:1–2. The fields record handling the garment, wrapping oneself again and covering a yawn with the hand at the chin. The baraita compares raising the voice to false prophets and describes merely audible prayer as showing little faith. -/
namespace Talmud.GesturesAndVoiceDuringPrayer
open Catalog

def paragraph1 : List String := ["וממשמש", "בבגדו", "אבל", "לא", "היה", "מתעטף", "וכשהוא", "מפהק", "היה", "מניח", "ידו", "על", "סנטרו"]
def paragraph2 : List String := ["מיתיבי", "המשמיע", "קולו", "בתפלתו", "הרי", "זה", "מקטני", "אמנה", "המגביה", "קולו", "בתפלתו", "הרי", "זה", "מנביאי", "השקר"]

def words : List String := paragraph1 ++ paragraph2
abbrev gestures393 := (true,false,true)
abbrev voice393 (raised : Bool) := if raised then "false prophets" else "little faith"

theorem textualCase  :
    ((words.drop 0).take 6 = ["וממשמש", "בבגדו", "אבל", "לא", "היה", "מתעטף"] ∧
     (words.drop 6).take 7 = ["וכשהוא", "מפהק", "היה", "מניח", "ידו", "על", "סנטרו"]) ∧
    (gestures393.1 = true ∧ gestures393.2.1 = false ∧ gestures393.2.2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 14).take 7 = ["המשמיע", "קולו", "בתפלתו", "הרי", "זה", "מקטני", "אמנה"] ∧
     (words.drop 21).take 7 = ["המגביה", "קולו", "בתפלתו", "הרי", "זה", "מנביאי", "השקר"]) ∧
    (voice393 r = "false prophets" ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.GesturesAndVoiceDuringPrayer
