import VerifiedTalmud.Catalog
/-! 12b:5. The flags mark a reason from Shmuel’s view and one from the view of Abaye and Rava. The Gemara says it was the second. No: Shmuel’s view makes no difference, and without the view of Abaye and Rava the Sages would not have stayed away. -/
namespace Talmud.FamilyLeftInSura
open Catalog

def words : List String := ["אישתאר", "מההיא", "משפחה", "בסורא", "ופרשו", "רבנן", "מינה", "ולאו", "משום", "דסבירא", "להו", "דשמואל", "אלא", "משום", "דסבירא", "להו", "כאביי", "ורבא"]

abbrev avoided (shmuelConcern abayeRavaConcern : Bool) := abayeRavaConcern

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 2 = ["להו", "דשמואל"]) else
  if p = «abaye» then decide ((words.drop 16).take 2 = ["כאביי", "ורבא"]) else
  if p = «rava» then decide ((words.drop 17).take 1 = ["ורבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 3 = ["ופרשו", "רבנן", "מינה"]) ∧
    (avoided s true = true ∧ avoided true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 5 = ["ולאו", "משום", "דסבירא", "להו", "דשמואל"]) ∧
    (avoided true a = avoided false a ∧ avoided s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.FamilyLeftInSura
