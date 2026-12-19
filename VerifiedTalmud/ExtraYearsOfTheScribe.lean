import VerifiedTalmud.Catalog
/-! 9b:5. Rav Naḥman attributes the date to a scribe who counts the six years of Greek rule in Elam. Express both conventions on the same time line to compare the date with the time of issue. Under that dating convention, a delay remains only when the inscription is more than six years ahead of the current year. This compares calendar numbers only. -/
namespace Talmud.ExtraYearsOfTheScribe
open Catalog

def words : List String := ["ההוא", "שטרא", "דהוה", "כתיב", "ביה"]

def context10ap1 : List String := ["שית", "שנין", "יתירתא", "סבור", "רבנן", "קמיה", "דרב'", "למימר", "האי", "שטר", "מאוחר", "הוא", "ניעכביה", "עד", "דמטיא", "זמניה", "ולא", "טריף", "אמר", "רב", "נחמן", "האי", "ספרא", "דוקנא", "כתביה", "והנך", "שית", "שנין", "דמלכו", "בעילם", "דאנן", "לא", "חשבינן", "להו", "הוא", "קחשיב", "ליה", "ובזמניה", "כתביה"]
def adjust (inscribed : Nat) (countsElam : Bool) := if countsElam then inscribed - 6 else inscribed
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context10ap1.drop 18).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase (issued : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 5 = ["ההוא", "שטרא", "דהוה", "כתיב", "ביה"]) ∧
    (((context10ap1.drop 0).take 3 = ["שית", "שנין", "יתירתא"] ∧ (context10ap1.drop 26).take 4 = ["שית", "שנין", "דמלכו", "בעילם"]) ∧ (adjust (issued+6) true = issued ∧ issued < adjust (issued+6) false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [adjust]

theorem consequence (today written : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 2 = ["ההוא", "שטרא"]) ∧
    (((context10ap1.drop 0).take 3 = ["שית", "שנין", "יתירתא"] ∧ (context10ap1.drop 26).take 4 = ["שית", "שנין", "דמלכו", "בעילם"]) ∧ (today < adjust written true ↔ today+6 < written)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [adjust]
  omega

end Talmud.ExtraYearsOfTheScribe
