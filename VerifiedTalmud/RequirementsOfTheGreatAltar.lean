import VerifiedTalmud.Catalog
/-! 119b:13, 119b:14, 119b:15. Classify these five derivations by the phrase emphasized, allowing the requirement of appearing before the Lord to be supplied by the previous clause. Apply the site restriction to each rite when appropriate to the offering. The wording of the two grounds differs even when the resulting site requirement agrees. Take the definite altar in the quotation to refer to the public altar. All five requirements in this comparison are absent as requirements on the small private altar. -/
namespace Talmud.RequirementsOfTheGreatAltar
open Catalog

def paragraph13 : List String := ["ואלו", "קדשים", "[וכו']:", "סמיכה", "דכתיב", "(ויקרא", "א,", "ג)", "לפני", "ה'", "וסמך"]
def paragraph14 : List String := ["שחיטת", "צפון", "דכתיב", "צפונה", "לפני", "ה'", "מתנות", "סביב", "דכתיב", "(ויקרא", "א,", "ה)", "וזרק", "על", "המזבח", "סביב", "(סביב)"]
def paragraph15 : List String := ["תנופה", "דכתיב", "(ויקרא", "יד,", "יב)", "והניף", "הכהן", "לפני", "ה'", "הגשה", "דכתיב", "(ויקרא", "ב,", "ח)", "והגישה", "אל", "המזבח:"]
def words : List String := paragraph13 ++ paragraph14 ++ paragraph15

inductive Rite where
  | hands | north | sides | wave | presentMeal
  deriving DecidableEq
inductive Wording where
  | beforeLord | theAltar
  deriving DecidableEq
open Rite Wording
def anchor : Rite → Wording
  | .hands | .north | .wave => .beforeLord
  | .sides | .presentMeal => .theAltar
def required (great : Bool) (r : Rite) :=
  match anchor r with
  | .beforeLord => great
  | .theAltar => great

theorem handsAndWaving (r : Rite) :
    ((words.drop 3).take 8 = ["סמיכה", "דכתיב", "(ויקרא", "א,", "ג)", "לפני", "ה'", "וסמך"]) ∧
    (anchor r = anchor hands ↔ r = hands ∨ r = north ∨ r = wave) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem northAndAround (g : Bool) :
    ((words.drop 11).take 6 = ["שחיטת", "צפון", "דכתיב", "צפונה", "לפני", "ה'"] ∧
     (words.drop 23).take 5 = ["וזרק", "על", "המזבח", "סביב", "(סביב)"]) ∧
    (anchor north ≠ anchor sides ∧ required g north = required g sides) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem presentation (r : Rite) :
    ((words.drop 33).take 4 = ["והניף", "הכהן", "לפני", "ה'"] ∧
     (words.drop 42).take 3 = ["והגישה", "אל", "המזבח:"]) ∧
    ((anchor r = anchor presentMeal ↔ r = sides ∨ r = presentMeal) ∧ required false r = false ∧ required true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RequirementsOfTheGreatAltar
