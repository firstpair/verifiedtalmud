import VerifiedTalmud.Catalog
/-! 37b:5–7. Degree one touches the corpse and degree two touches the one who touched. The speaker called “Yosef the permitter” is Yose ben Yoezer. The objection holds that the second degree is also impure by Torah law. -/
namespace Talmud.DegreesOfCorpseContact
open Catalog

def paragraph5 : List String := ["ועל", "דיקרב", "למיתא", "מסאב", "וקרו", "ליה", "יוסף", "שריא:", "יוסף", "אסרא", "מיבעי", "ליה", "ועוד", "דאורייתא", "היא", "דכתיב", "(במדבר", "יט,", "טז)", "וכל", "אשר", "יגע", "על", "פני", "השדה", "בחלל", "חרב", "או", "במת", "וגו'"]
def paragraph6 : List String := ["דאורייתא", "דיקרב", "טמא", "דיקרב", "בדיקרב", "טהור", "ואתו", "אינהו", "וגזור", "אפילו", "דיקרב", "בדיקרב", "ואתא", "איהו", "ואוקמה", "אדאורייתא"]
def paragraph7 : List String := ["דיקרב", "בדיקרב", "נמי", "דאורייתא", "הוא", "דכתיב", "(במדבר", "יט,", "כב)", "וכל", "אשר", "יגע", "בו", "הטמא", "יטמא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «yose-b-yoezer» then decide ((words.drop 4).take 3 = ["וקרו", "ליה", "יוסף"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «yose-b-yoezer» = true ∧
     (words.drop 36).take 6 = ["ואתו", "אינהו", "וגזור", "אפילו", "דיקרב", "בדיקרב"]) ∧
    ((d ≤ 2 ∧ ¬ d ≤ 1) ↔ d = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Nat) :
    (inPassage «yose-b-yoezer» = true ∧
     (words.drop 46).take 5 = ["דיקרב", "בדיקרב", "נמי", "דאורייתא", "הוא"]) ∧
    (d ≤ 1 → d ≤ 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DegreesOfCorpseContact
