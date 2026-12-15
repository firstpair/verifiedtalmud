import VerifiedTalmud.Catalog
/-! 86a:1. The first flag marks an act that counts as slaughter, the second one that makes the bird unfit. Tearing loose is no slaughter at all, so no covering. The flags are as before. Following Rabbi Ḥiyya bar Abba, a slaughter unfit for eating is still called slaughter, so covering applies. -/
namespace Talmud.TearingLooseIsNoSlaughter
open Catalog

def words : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "צא", "נחור", "דלאו", "שחיטה", "היא", "כלל", "אבל", "צא", "טרוף", "אימא", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה", "וליבעי", "כסוי", "קמ\"ל", "כדר'", "חייא", "בר", "אבא"]

abbrev requiresCover (isSlaughter _unfit : Bool) : Bool := isSlaughter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 24).take 3 = ["חייא", "בר", "אבא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 5).take 6 = ["צא", "נחור", "דלאו", "שחיטה", "היא", "כלל"]) ∧
    (requiresCover false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 15).take 5 = ["שחיטה", "שאינה", "ראויה", "שמה", "שחיטה"]) ∧
    (requiresCover true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TearingLooseIsNoSlaughter
