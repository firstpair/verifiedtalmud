import VerifiedTalmud.Catalog
/-! 119b:20–21. The first flag marks a perforation in the hide, the second that the ink passes over it. If the hide is perforated, the writing would seem incomplete. In the West they say that a perforation over which the ink passes is not a perforation. -/
namespace Talmud.InkThatPassesOverAHole
open Catalog

def paragraph20 : List String := ["מתקיף", "לה", "רב", "אחא", "בר", "יעקב", "אלא", "מעתה", "תפילין", "היכי", "כתבינן", "הא", "בעינן", "כתיבה", "תמה", "וליכא"]
def paragraph21 : List String := ["אשתמיטתיה", "הא", "דאמרי", "במערבא", "כל", "נקב", "שהדיו", "עובר", "עליו", "אינו", "נקב"]

def words : List String := paragraph20 ++ paragraph21
abbrev completeWriting (hole inkPasses : Bool) := !hole || inkPasses

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 2).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 11).take 5 = ["הא", "בעינן", "כתיבה", "תמה", "וליכא"]) ∧
    (completeWriting true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 20).take 7 = ["כל", "נקב", "שהדיו", "עובר", "עליו", "אינו", "נקב"]) ∧
    (completeWriting h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.InkThatPassesOverAHole
