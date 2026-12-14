import VerifiedTalmud.Catalog
/-! 19a:6–8. The first flag says he specified silver or gold, the second that the material is sold by weight in his place. Rav Yehuda: only a specified material binds; otherwise, says Raḥava, even pitch suffices where pitch is weighed. The numbers are the onions weighed on the scale and the two or three thrown in afterward. Extra onions do not cancel that onions are sold by weight; the scale weight is still a weight. -/
namespace Talmud.WeightVowedInPitchOrOnions
open Catalog

def paragraph6 : List String := ["גמ׳", "מאי", "אם", "כסף", "כסף", "אם", "זהב", "זהב", "אמר", "רב", "יהודה", "פירש", "כסף", "כסף", "פירש", "זהב", "זהב", "פשיטא", "הא", "קמ\"ל", "טעמא", "דפירש", "הא", "לא", "פירש", "פטר", "נפשיה", "בכל", "דהו"]
def paragraph7 : List String := ["כרחבה", "דאמר", "רחבה", "באתרא", "דתקלי", "כופרא", "פטר", "נפשיה", "אפי'", "בכופרא", "פשיטא", "לא", "צריכא", "דאיכא", "דתקל", "ואיכא", "דכייל", "מהו", "דתימא", "כיון", "דכולהו", "לא", "תקלי", "לא", "קמ\"ל"]
def paragraph8 : List String := ["אמר", "רב", "פפא", "באתרא", "דתקלי", "שמכי", "פטר", "נפשיה", "אפי'", "בשמכי", "פשיטא", "לא", "צריכא", "דבתר", "דשקלי", "שדו", "תרי", "תלתא", "מהו", "דתימא", "בטיל", "תורת", "משקל", "קמ\"ל:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev exempt (specified weighedLocally : Bool) : Bool := !specified && weighedLocally
abbrev weighedTotal (scaleWeight extras : Nat) : Nat := scaleWeight + extras

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rahava» then decide ((words.drop 29).take 2 = ["כרחבה", "דאמר"]) else
  if p = «rav-pappa» then decide ((words.drop 54).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rahava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 32).take 7 = ["באתרא", "דתקלי", "כופרא", "פטר", "נפשיה", "אפי'", "בכופרא"]) ∧
    (exempt s w = true ↔ s = false ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (w : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rahava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 67).take 5 = ["דבתר", "דשקלי", "שדו", "תרי", "תלתא"]) ∧
    (weighedTotal w 3 - 3 = w ∧ weighedTotal w 2 = w + 2) := by
  refine ⟨by decide, ?_⟩
  unfold weighedTotal
  omega

end Talmud.WeightVowedInPitchOrOnions
