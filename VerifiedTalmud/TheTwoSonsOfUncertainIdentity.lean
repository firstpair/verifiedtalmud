import VerifiedTalmud.Catalog
/-! 99a:1–2. Label the two mothers and two mixed sons by booleans. The known sons marry across families and die childless. Changing the hidden matching exchanges which woman is the mother and which is the possible yevama. For every son and candidate, one matching makes her the widow and the other his mother. Covering both possibilities explains the four acts without creating a bond with a mother. -/
namespace Talmud.TheTwoSonsOfUncertainIdentity
open Catalog

def paragraph1 : List String := ["תנו", "רבנן", "יש", "חולץ", "לאמו", "מספק", "לאחותו", "מספק", "לבתו", "מספק"]
def paragraph2 : List String := ["כיצד", "אמו", "ואשה", "אחרת", "ולהן", "שני", "זכרים", "וחזרו", "וילדו", "שני", "זכרים", "במחבא", "ובא", "בנה", "של", "זו", "ונשא", "אמו", "של", "זה", "ובנה", "של", "זו", "נשא", "אמו", "של", "זה", "ומתו", "בלא", "בנים", "זה", "חולץ", "לשתיהן", "וזה", "חולץ", "לשתיהן", "נמצא", "כל", "אחד", "ואחד", "חולץ", "לאמו", "מספק"]

def words : List String := paragraph1 ++ paragraph2
abbrev mother1451 (swapped son : Bool) := xor swapped son
abbrev widow1451 (swapped son : Bool) := !(mother1451 swapped son)

theorem textualCase (s : Bool) :
    ((words.drop 2).take 4 = ["יש", "חולץ", "לאמו", "מספק"] ∧
     (words.drop 17).take 5 = ["וחזרו", "וילדו", "שני", "זכרים", "במחבא"] ∧
     (words.drop 22).take 8 = ["ובא", "בנה", "של", "זו", "ונשא", "אמו", "של", "זה"]) ∧
    (widow1451 true s ≠ widow1451 false s ∧ mother1451 true s = widow1451 false s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s w : Bool) :
    ((words.drop 40).take 6 = ["זה", "חולץ", "לשתיהן", "וזה", "חולץ", "לשתיהן"] ∧
     (words.drop 46).take 7 = ["נמצא", "כל", "אחד", "ואחד", "חולץ", "לאמו", "מספק"]) ∧
    ((w = widow1451 false s ∨ w = widow1451 true s) ∧ (w = mother1451 false s ∨ w = mother1451 true s) ∧ (∀ swap : Bool, mother1451 swap s ≠ widow1451 swap s)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.TheTwoSonsOfUncertainIdentity
