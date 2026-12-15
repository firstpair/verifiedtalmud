import VerifiedTalmud.Catalog
/-! 75b:9–11. The flags mark crumbs pressed into one mass and crumbs that still look like bread. The first answer sets the baraita where the crumbs were pressed together, which counts as bread whatever their look. Rav Sheshet says the bread blessing even over crumbs smaller than an olive-bulk; Rava adds that they must still look like bread. Crumbs neither pressed nor looking like bread do not get it. -/
namespace Talmud.CrumbsWithTheLookOfBread
open Catalog

def paragraph9 : List String := ["הכא", "במאי", "עסקינן", "בשעירסן"]
def paragraph10 : List String := ["אי", "הכי", "היינו", "דקתני", "עלה", "והוא", "שאכלן", "בכדי", "אכילת", "פרס", "ואי", "בשעירסן", "שאכלו", "מיבעי", "ליה", "אלא", "הכא", "במאי", "עסקינן", "בבא", "מלחם", "גדול"]
def paragraph11 : List String := ["מאי", "הוי", "עלה", "רב", "ששת", "אמר", "אפילו", "פירורין", "שאין", "בהן", "כזית", "אמר", "רבא", "והוא", "דאיכא", "תוריתא", "דנהמא", "עלייהו:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev hamotzi (pressedTogether breadLook : Bool) : Bool := pressedTogether || breadLook

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 29).take 3 = ["רב", "ששת", "אמר"]) else
  if p = «rava» then decide ((words.drop 37).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["הכא", "במאי", "עסקינן", "בשעירסן"]) ∧
    (hamotzi true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 8 = ["רב", "ששת", "אמר", "אפילו", "פירורין", "שאין", "בהן", "כזית"]) ∧
    (hamotzi p true = true ∧ hamotzi false false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CrumbsWithTheLookOfBread
