import VerifiedTalmud.Catalog
/-! 41b:2. Model only the two perceptions attributed to onlookers, with the sea concern independent of a visible image. Treat cloudiness as obscuring the reflection in the water-filled depression. -/
namespace Talmud.ReflectionsInCloudyWater
open Catalog

def words : List String := ["גמ׳", "אין", "שוחטין", "לא", "לתוך", "וכו':", "מאי", "שנא", "לתוך", "ימים", "דלא", "דאמרי", "לשרא", "דימא", "קא", "שחיט", "לתוך", "עוגה", "של", "מים", "נמי", "אמרי", "לבבואה", "קא", "שחיט", "אמר", "רבא", "בעכורים", "שנו:"]

abbrev suspicion (sea cloudy : Bool) := sea || !cloudy

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 26).take 1 = ["רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 5 = ["דאמרי", "לשרא", "דימא", "קא", "שחיט"] ∧
     (words.drop 16).take 9 = ["לתוך", "עוגה", "של", "מים", "נמי", "אמרי", "לבבואה", "קא", "שחיט"]) ∧
    (suspicion true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 25).take 4 = ["אמר", "רבא", "בעכורים", "שנו:"]) ∧
    (suspicion s c = false ↔ s = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.ReflectionsInCloudyWater
