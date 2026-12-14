import VerifiedTalmud.Catalog
/-! 33b:13–14. Count the outer colonnade and the one within it once each. Score the two versions he disclaims as zero and the practice of Rav and Shmuel as one. -/
namespace Talmud.DoubleColonnadeSources
open Catalog

def paragraph13 : List String := ["דאמר", "רחבא", "אמר", "ר'", "יהודה", "הר", "הבית", "סטיו", "כפול", "היה", "והיה", "סטיו", "לפנים", "מסטיו"]
def paragraph14 : List String := ["אמר", "רב", "יוסף", "אנא", "לא", "האי", "ידענא", "ולא", "האי", "ידענא", "אלא", "מדרב", "ושמואל", "ידענא", "דתקינו", "לן", "מרגניתא", "בבבל"]

def words : List String := paragraph13 ++ paragraph14


def inPassage (p : Person) : Bool :=
  if p = «rahava» then decide ((words.drop 1).take 1 = ["רחבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 16).take 1 = ["יוסף"]) else
  if p = «rav» then decide ((words.drop 25).take 1 = ["מדרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 26).take 1 = ["ושמואל"]) else
  false

theorem textualCase (inner outer : Nat) :
    (inPassage «rahava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 7 = ["סטיו", "כפול", "היה", "והיה", "סטיו", "לפנים", "מסטיו"]) ∧
    (inner = 1 → outer = 1 → inner + outer = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rahava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 7 = ["אנא", "לא", "האי", "ידענא", "ולא", "האי", "ידענא"] ∧
     (words.drop 25).take 3 = ["מדרב", "ושמואל", "ידענא"]) ∧
    (a = 0 → b = 0 → c = 1 → a + b + c = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DoubleColonnadeSources
