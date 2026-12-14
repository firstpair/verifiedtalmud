import VerifiedTalmud.Catalog
/-! 5b:1–2. The principle takes the smaller. The numbers stand for a small and a large face. Rav Aḥa bar Yaakov reports Rav Huna’s analogy with the face of Isaac. The suggestion to learn from the face above is set aside by the same principle. -/
namespace Talmud.GraspTheSmallerMeasure
open Catalog

def paragraph1 : List String := ["דבר", "יוכני", "תפשת", "מרובה", "לא", "תפשת", "תפשת", "מועט", "תפשת", "ואימא", "כאפי", "דציפרתא", "דזוטר", "טובא", "אמר", "רב", "אחא", "בר", "יעקב", "רב", "הונא", "פני", "פני", "גמר", "כתיב", "הכא", "אל", "פני", "הכפורת", "וכתיב", "התם", "(בראשית", "כז,", "ל)", "מאת", "פני", "יצחק", "אביו"]
def paragraph2 : List String := ["ונילף", "מפנים", "של", "מעלה", "דכתיב", "(בראשית", "לג,", "י)", "כראות", "פני", "אלהים", "ותרצני", "תפשת", "מרובה", "לא", "תפשת", "תפשת", "מועט", "תפשת"]

def words : List String := paragraph1 ++ paragraph2
abbrev grasp (a b : Nat) : Nat := min a b
abbrev rejects (candidate chosen : Nat) : Bool := decide (chosen < candidate)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 15).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  if p = «rav-huna» then decide ((words.drop 19).take 2 = ["רב", "הונא"]) else
  if p = «isaac» then decide ((words.drop 36).take 1 = ["יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 2).take 7 = ["תפשת", "מרובה", "לא", "תפשת", "תפשת", "מועט", "תפשת"]) ∧
    (grasp 1 5 = 1 ∧ grasp 5 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 38).take 4 = ["ונילף", "מפנים", "של", "מעלה"]) ∧
    (rejects 100 1 = true ∧ rejects 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GraspTheSmallerMeasure
