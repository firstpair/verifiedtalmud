import VerifiedTalmud.Catalog
/-! 155b:11. The flag marks a dog. Because a dog’s food is scarce, God makes it stay in its stomach three days; the mishna counts the impurity in a dog for three days. The first flag marks a dog, the second that the swallowed item would have fallen into a fire and burned. For birds and fish it lasts only as long as it takes for that. -/
namespace Talmud.DogsFoodLingersThreeDays
open Catalog

def words : List String := ["דרש", "רבי", "יונה", "אפיתחא", "דבי", "נשיאה", "מאי", "דכתיב", "(משלי", "כט,", "ז)", "(יודע)", "צדיק", "דין", "דלים", "יודע", "הקב\"ה", "בכלב", "שמזונותיו", "מועטין", "לפיכך", "שוהה", "אכילתו", "במעיו", "ג'", "ימים", "כדתנן", "כמה", "תשהה", "אכילתו", "במעיו", "ויהא", "טמא", "בכלב", "ג'", "ימים", "מעת", "לעת", "ובעופות", "ובדגים", "כדי", "שתפול", "לאור", "ותשרף"]

abbrev digestDays (isDog : Bool) : Nat := if isDog then 3 else 0
abbrev stillImpure (isDog burned : Bool) : Bool := !isDog && !burned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 0).take 3 = ["דרש", "רבי", "יונה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 21).take 3 = ["שוהה", "אכילתו", "במעיו"]) ∧
    (digestDays true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 40).take 4 = ["כדי", "שתפול", "לאור", "ותשרף"]) ∧
    (stillImpure false b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DogsFoodLingersThreeDays
