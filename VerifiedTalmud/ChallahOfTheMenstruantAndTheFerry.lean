import VerifiedTalmud.Catalog
/-! 27a:10–11. With a minor priest present he eats the one portion. Without him the first is burned in the oven and a second is separated for an adult priest, so that the law of ḥalla is not forgotten. Ravina, who states this, has namesakes and is not linked. Three travelled together and Rav Amram had stepped away. Her question was whether one impure from a corpse may immerse and eat teruma of outside the Land. -/
namespace Talmud.ChallahOfTheMenstruantAndTheFerry
open Catalog

def paragraph10 : List String := ["אמר", "רבינא", "הילכך", "נדה", "קוצה", "חלה", "ואוכל", "לה", "כהן", "קטן", "ואי", "ליכא", "כהן", "קטן", "שקלה", "לה", "בריש", "מסא", "ושדיא", "בתנורא", "והדר", "מפרשא", "חלה", "אחריתי", "כי", "היכי", "דלא", "תשתכח", "תורת", "חלה", "ואוכל", "לה", "כהן", "גדול"]
def paragraph11 : List String := ["רב", "נחמן", "ורב", "עמרם", "ורמי", "בר", "חמא", "הוו", "קאזלי", "בארבא", "סליק", "רב", "עמרם", "לאפנויי", "אתאי", "ההיא", "איתתא", "עלת", "קמייהו", "אמרה", "להו", "טמא", "מת", "מהו", "שיטבול", "ואוכל", "תרומת", "חוצה", "לארץ", "אמר", "ליה", "רב", "נחמן", "לרמי", "בר", "חמא"]

def words : List String := paragraph10 ++ paragraph11
abbrev portions (minorPriestPresent : Bool) : Nat := if minorPriestPresent then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 34).take 2 = ["רב", "נחמן"]) else
  if p = «rav-amram» then decide ((words.drop 36).take 2 = ["ורב", "עמרם"]) else
  if p = «rami-b-hama» then decide ((words.drop 38).take 3 = ["ורמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 10).take 4 = ["ואי", "ליכא", "כהן", "קטן"] ∧
     (words.drop 20).take 10 = ["והדר", "מפרשא", "חלה", "אחריתי", "כי", "היכי", "דלא", "תשתכח", "תורת", "חלה"]) ∧
    (portions true = 1 ∧ portions false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t away : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 34).take 14 = ["רב", "נחמן", "ורב", "עמרם", "ורמי", "בר", "חמא", "הוו", "קאזלי", "בארבא", "סליק", "רב", "עמרם", "לאפנויי"]) ∧
    (t = 3 → away = 1 → t - away = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ChallahOfTheMenstruantAndTheFerry
