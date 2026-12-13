import VerifiedTalmud.Catalog
/-! 76a:5. Abaye excludes one proposed ground of liability without ruling on other grounds. -/
namespace Talmud.KinshipGround
open Catalog

def words : List String := ["אמר", "אביי", "אמר", "קרא", "אשת", "בנך", "היא", "משום", "אשת", "בנך", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "אשת", "בנה"]

def ground (p : Person) (his _hers : Bool) : Prop := p = «abaye» ∧ his = true
theorem hisOnly (a b : Bool) : ground «abaye» a b ↔ a = true := by cases b <;> simp [ground]
theorem bothRoles (b : Bool) : ground «abaye» true b ∧ ¬ ground «abaye» false b := by
  simp [hisOnly]
theorem wordingTest : words[9]? = some "בנך" ∧ words[17]? = some "בנה" ∧
    ¬ ground «abaye» false true := by simp [words,ground]

end Talmud.KinshipGround
