import VerifiedTalmud.Catalog
/-! 96b:4. In the reply’s metaphor, once wheat has become flour the second grinding adds no new change of category. The contrast turns on which starting material is already in the resulting state. -/
namespace Talmud.GrindingFlourInTheHeavenlyReply
open Catalog

def words : List String := ["הוה", "קטיל", "ואזל", "עד", "דמטא", "להיכלא", "אדליק", "ביה", "נורא", "גבה", "היכלא", "דרכו", "ביה", "מן", "שמיא", "שנאמר", "(איכה", "א,", "טו)", "גת", "דרך", "ה'", "לבתולת", "בת", "יהודה", "קא", "זיחא", "דעתיה", "נפקא", "בת", "קלא", "ואמרה", "ליה", "עמא", "קטילא", "קטלת", "היכלא", "קליא", "קלית", "קימחא", "טחינא", "טחינת", "שנאמר", "(ישעיהו", "מז,", "ב)", "קחי", "רחים", "וטחני", "קמח", "גלי", "צמתך", "חשפי", "שובל", "גלי", "שוק", "עברי", "נהרות", "חטים", "לא", "נאמר", "אלא", "קמח"]

inductive Material where | wheat | flour deriving DecidableEq
open Material
abbrev grind (_m : Material) := flour
abbrev changes (m : Material) := grind m ≠ m

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 43).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (m : Material) :
    (inPassage «isaiah» = true ∧
     (words.drop 39).take 3 = ["קימחא", "טחינא", "טחינת"] ∧
     (words.drop 43).take 7 = ["(ישעיהו", "מז,", "ב)", "קחי", "רחים", "וטחני", "קמח"]) ∧
    (grind (grind m) = grind m) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (m : Material) :
    (inPassage «isaiah» = true ∧
     (words.drop 58).take 5 = ["חטים", "לא", "נאמר", "אלא", "קמח"]) ∧
    (¬ changes m ↔ m = flour) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.GrindingFlourInTheHeavenlyReply
