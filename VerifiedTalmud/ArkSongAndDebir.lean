import VerifiedTalmud.Catalog
/-! 24b:18–19. A true flag marks the verse of the ark setting out. Rabbi Yitzḥak, whose statement it is, is not named in the model. Count Debir and Kiriath Sepher as two names of one city, which is the basis for the Persian usage Rav explains. -/
namespace Talmud.ArkSongAndDebir
open Catalog

def paragraph18 : List String := ["רב", "אשי", "מתני", "לה", "להא", "דר'", "יצחק", "אהא", "(במדבר", "י,", "לה)", "ויהי", "בנסוע", "הארון", "ויאמר", "משה", "קומה", "ה'", "ישראל", "מאי", "אמרו", "אמר", "ר'", "יצחק", "רוני", "רוני", "השיטה", "וכו'"]
def paragraph19 : List String := ["אמר", "רב", "כמאן", "קרו", "פרסאי", "לספרא", "דביר", "מהכא", "(שופטים", "א,", "יא)", "ושם", "דביר", "לפנים", "קרית", "ספר"]

def words : List String := paragraph18 ++ paragraph19
abbrev attachedHere (arkSetOut : Bool) := arkSetOut

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «moses» then decide ((words.drop 14).take 2 = ["ויאמר", "משה"]) else
  if p = «rav» then decide ((words.drop 28).take 3 = ["אמר", "רב", "כמאן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «moses» = true ∧
     inPassage «rav» = true ∧
     (words.drop 24).take 3 = ["רוני", "רוני", "השיטה"]) ∧
    (attachedHere a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (names cities : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «moses» = true ∧
     inPassage «rav» = true ∧
     (words.drop 39).take 5 = ["ושם", "דביר", "לפנים", "קרית", "ספר"]) ∧
    (names = 2 → cities = 1 → names - cities = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ArkSongAndDebir
