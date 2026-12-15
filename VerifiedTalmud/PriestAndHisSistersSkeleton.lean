import VerifiedTalmud.Catalog
/-! 43b:7–8. The first flag says the body is whole, the second that a spine, a skull or most of the skeleton is present. For her he becomes impure, but not for separate limbs, an olive-bulk of a corpse or a ladleful of corpse dust. The tradent, read in the English as Rav Kahana son of Rabbi Eliezer ben Ya’akov, is left unnamed: plain Rav Kahana is not split in the catalog, and the two Rabbi Eliezer ben Ya’akov entries cannot be told apart. “And say to them” adds another impurity: the spine, the skull and the majority of the skeleton by build or by number also permit him to become impure. -/
namespace Talmud.PriestAndHisSistersSkeleton
open Catalog

def paragraph7 : List String := ["והתניא", "רב", "כהנא", "בר\"א", "בן", "יעקב", "לה", "מיטמא", "ואינו", "מיטמא", "לאברים", "פרט", "לכזית", "מן", "המת", "וכזית", "נצל", "ומלא", "תרווד", "רקב"]
def paragraph8 : List String := ["יכול", "לא", "יטמא", "לשדרה", "ולגולגולת", "ולרוב", "בניינה", "ולרוב", "מניינה", "כתיב", "(ויקרא", "כא,", "א)", "ואמרת", "אליהם", "הוסיף", "לך", "הכתוב", "טומאה", "אחרת"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayBecomeImpure (whole majorityOfBones : Bool) : Bool := whole || majorityOfBones

theorem textualCase (m : Bool) :
    ((words.drop 6).take 5 = ["לה", "מיטמא", "ואינו", "מיטמא", "לאברים"]) ∧
    (mayBecomeImpure false false = false ∧ mayBecomeImpure true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w : Bool) :
    ((words.drop 35).take 5 = ["הוסיף", "לך", "הכתוב", "טומאה", "אחרת"]) ∧
    (mayBecomeImpure w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.PriestAndHisSistersSkeleton
