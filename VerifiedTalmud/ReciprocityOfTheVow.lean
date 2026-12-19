import VerifiedTalmud.Catalog
/-! 5a:3, 5a:4. Record the declarant first. The proposed reading of the vow against benefit from the other gives the same result under either default once the reverse direction is explicitly ruled out. The objection motivates a revision of Rabbi Yosei son of Rabbi Ḥanina’s reported wording. Distinguish the express two-way formulation from the ordinary one-way clause under examination. -/
namespace Talmud.ReciprocityOfTheVow
open Catalog

def paragraph3 : List String := ["את", "עלי", "חרם", "הנודר", "אסור", "אבל", "מודר", "לא", "כגון", "דפריש", "ואנא", "עלך", "לא"]
def paragraph4 : List String := ["אבל", "סתמא", "מאי", "שניהן", "אסורים", "הא", "מדקתני", "סיפא", "הריני", "עליך", "ואת", "עלי", "שניהן", "אסורין", "הדין", "הוא", "דשניהם", "אסורין", "הא", "סתמא", "הוא", "אסור", "וחברו", "מותר"]

def words : List String := paragraph3 ++ paragraph4
def context5ap5 : List String := ["אלא", "הכי", "אתמר", "דר'", "יוסי", "בר'", "חנינא", "מודר", "אני", "לך", "שניהם", "אסורין", "מודרני", "הימך", "הוא", "אסור", "וחברו", "מותר"]
def prohibition (both excludeReverse : Bool) := (true,both && !excludeReverse)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((context5ap5.drop 3).take 4 = ["דר'", "יוסי", "בר'", "חנינא"]) else
  false

theorem expressDisclaimer (both : Bool) :
    ((words.drop 8).take 5 = ["כגון", "דפריש", "ואנא", "עלך", "לא"]) ∧
    (prohibition both true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases both <;> decide

theorem unspecified  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 31).take 6 = ["הא", "סתמא", "הוא", "אסור", "וחברו", "מותר"]) ∧
    (prohibition true false = (true,true) ∧ prohibition false false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReciprocityOfTheVow
