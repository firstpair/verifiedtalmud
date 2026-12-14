import VerifiedTalmud.Catalog
/-! 22b:7–8. Yeiva, the father-in-law of Ashyan bar Nidbakh, reports Rav’s ruling. Rav Zevid adds that the wall is sloped so that no one stands on it to look in. The four cubits apply when the walls stand on two sides of the window. -/
namespace Talmud.PerpendicularWallBesideTheWindow
open Catalog

def paragraph7 : List String := ["וכמה", "אמר", "ייבא", "חמוה", "דאשיין", "בר", "נדבך", "משמיה", "דרב", "כמלא", "רחב", "חלון", "והלא", "מציץ", "א\"ר", "זביד", "במדיר", "את", "כותלו"]
def paragraph8 : List String := ["והא", "אנן", "תנן", "ארבע", "אמות", "לא", "קשיא", "כאן", "מרוח", "אחת", "כאן", "משתי", "רוחות"]

def words : List String := paragraph7 ++ paragraph8
abbrev wallGap (windowWidth : Nat) (twoSides : Bool) : Nat := if twoSides then 4 else windowWidth

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 1 = ["דרב"]) else
  if p = «rav-zevid» then decide ((words.drop 15).take 1 = ["זביד"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 9).take 3 = ["כמלא", "רחב", "חלון"]) ∧
    (wallGap w false = w) := by
  refine ⟨by decide, ?_⟩
  simp [wallGap]

theorem consequence (w : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 26).take 6 = ["כאן", "מרוח", "אחת", "כאן", "משתי", "רוחות"]) ∧
    (wallGap w true = 4) := by
  refine ⟨by decide, ?_⟩
  simp [wallGap]

end Talmud.PerpendicularWallBesideTheWindow
