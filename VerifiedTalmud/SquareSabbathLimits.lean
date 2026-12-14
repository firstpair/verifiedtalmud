import VerifiedTalmud.Catalog
/-! 49b:7–8. Take two thousand cubits in each of two opposite directions. Let x and y be distances along the two axes. The Sages’ square bounds each separately, which is the gain at the corners over Rabbi Ḥanina ben Antigonos’s circle. -/
namespace Talmud.SquareSabbathLimits
open Catalog

def paragraph7 : List String := ["אם", "אינו", "מכיר", "או", "שאינו", "בקי", "בהלכה", "ואמר", "שביתתי", "במקומי", "זכה", "לו", "מקומו", "אלפים", "אמה", "לכל", "רוח"]
def paragraph8 : List String := ["עגולות", "דברי", "ר'", "חנינא", "בן", "אנטיגנוס", "וחכמים", "אומרים", "מרובעות", "כטבלא", "מרובעת", "כדי", "שיהיה", "נשכר", "לזויות"]

def words : List String := paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 20).take 3 = ["חנינא", "בן", "אנטיגנוס"]) else
  false

theorem textualCase (r : Nat) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 10).take 7 = ["זכה", "לו", "מקומו", "אלפים", "אמה", "לכל", "רוח"]) ∧
    (r = 2000 → 2*r = 4000) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (x y r : Nat) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 25).take 7 = ["מרובעות", "כטבלא", "מרובעת", "כדי", "שיהיה", "נשכר", "לזויות"]) ∧
    (x ≤ r → y ≤ r → x + y ≤ 2*r) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SquareSabbathLimits
