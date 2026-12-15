import VerifiedTalmud.Catalog
/-! 58b:1–2. He begins at the northeast corner and goes round northwest, southwest and southeast, standing at each of the four corners. Rabbi Eliezer (the Tanna Rabbi Eliezer ben Hyrcanus) has him sprinkle all four corners from one place, since the altar was only a cubit square. -/
namespace Talmud.CirclingOrStandingAtTheGoldenAltar
open Catalog

def paragraph1 : List String := ["מתני׳", "(ויקרא", "טז,", "יח)", "ויצא", "אל", "המזבח", "אשר", "לפני", "ה'", "זה", "מזבח", "הזהב", "התחיל", "מחטא", "ויורד", "מהיכן", "הוא", "מתחיל", "מקרן", "מזרחית", "צפונית", "צפונית", "מערבית", "מערבית", "דרומית", "דרומית", "מזרחית", "מקום", "שהוא", "מתחיל", "בחטאת", "על", "מזבח", "החיצון", "משם", "היה", "גומר", "על", "מזבח", "הפנימי"]
def paragraph2 : List String := ["רבי", "אליעזר", "אומר", "במקומו", "היה", "עומד", "ומחטא"]

def words : List String := paragraph1 ++ paragraph2
abbrev placesStood (standsInPlace : Bool) : Nat := if standsInPlace then 1 else 4
abbrev cornersSprinkled (standsInPlace : Bool) : Nat := if standsInPlace then 4 else 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 42).take 1 = ["אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 6 = ["מהיכן", "הוא", "מתחיל", "מקרן", "מזרחית", "צפונית"]) ∧
    (placesStood false = 4 ∧ cornersSprinkled false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 44).take 4 = ["במקומו", "היה", "עומד", "ומחטא"]) ∧
    (placesStood true = 1 ∧ cornersSprinkled true = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CirclingOrStandingAtTheGoldenAltar
