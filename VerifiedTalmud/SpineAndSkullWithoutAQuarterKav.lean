import VerifiedTalmud.Catalog
/-! 53a:1. The flags say the bones form a whole spine or skull and that they amount to a quarter-kav. Rava applies the ruling to a spine or skull without a quarter-kav, after he heard it from Rabbi Akiva, who is written as an abbreviation and is not linked. Then only a quarter-kav of bones obliges him to shave. -/
namespace Talmud.SpineAndSkullWithoutAQuarterKav
open Catalog

def words : List String := ["והא", "רבא", "הוא", "דאמר", "לא", "נצרכה", "אלא", "לשדרה", "וגולגולת", "שאין", "בהן", "רובע", "עצמות", "בתר", "דשמעה", "מר\"ע"]

abbrev naziriteShaves (wholeSpineOrSkull quarterKavOfBones : Bool) : Bool := wholeSpineOrSkull || quarterKavOfBones

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["והא", "רבא", "הוא"]) else
  false

theorem textualCase (q : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 9 = ["לא", "נצרכה", "אלא", "לשדרה", "וגולגולת", "שאין", "בהן", "רובע", "עצמות"]) ∧
    (naziriteShaves true q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["והא", "רבא", "הוא", "דאמר"]) ∧
    (naziriteShaves false false = false ∧ naziriteShaves false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpineAndSkullWithoutAQuarterKav
