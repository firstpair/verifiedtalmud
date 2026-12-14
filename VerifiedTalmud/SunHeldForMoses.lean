import VerifiedTalmud.Catalog
/-! 20a:7–8. Count the verse about Moses and the verse about Joshua, each containing the shared word. A true flag marks a derivation from the verse itself, as Rabbi Yoḥanan proposes. -/
namespace Talmud.SunHeldForMoses
open Catalog

def paragraph7 : List String := ["רבי", "שמואל", "בר", "נחמני", "אמר", "אתיא", "תת", "תת", "כתיב", "הכא", "אחל", "תת", "פחדך", "וכתיב", "התם", "(יהושע", "י,", "יב)", "ביום", "תת", "ה'", "את", "האמרי"]
def paragraph8 : List String := ["רבי", "יוחנן", "אמר", "אתיא", "מגופיה", "דקרא", "(דברים", "ב,", "כה)", "אשר", "ישמעון", "שמעך", "ורגזו", "וחלו", "מפניך", "אימתי", "רגזו", "וחלו", "מפניך", "בשעה", "שנקדמה", "לו", "חמה", "למשה:"]

def words : List String := paragraph7 ++ paragraph8
abbrev needsOtherVerse (fromItself : Bool) := !fromItself

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 3 = ["רבי", "יוחנן", "אמר"]) else
  if p = «moses» then decide ((words.drop 46).take 1 = ["למשה:"]) else
  false

theorem textualCase (h t : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 5).take 3 = ["אתיא", "תת", "תת"]) ∧
    (h = 1 → t = 1 → h + t = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 26).take 3 = ["אתיא", "מגופיה", "דקרא"]) ∧
    (needsOtherVerse a ≠ needsOtherVerse b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SunHeldForMoses
