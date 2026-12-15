import VerifiedTalmud.Catalog
/-! 63b:5. Compare the noun in the short mishna citation with the noun following Rav Yehuda’s name. Assume the two terms designate the same object in this gloss. Transfer a classification through that identity. -/
namespace Talmud.TheTwoTermsInRavYehudasGloss
open Catalog

def words : List String := ["בירית", "טהורה:", "אמר", "רב", "יהודה", "בירית", "זו", "אצעדה"]

abbrev subject := words[0]!
abbrev gloss := words[7]!

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 2 = ["בירית", "טהורה:"]) ∧
    (subject = words[5]! ∧ words[1]! = "טהורה:") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (denote : String → Nat) (pure : Nat → Prop) (eq : denote subject = denote gloss) (h : pure (denote subject)) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 3 = ["בירית", "זו", "אצעדה"]) ∧
    (gloss = "אצעדה" ∧ pure (denote gloss)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, eq ▸ h⟩

end Talmud.TheTwoTermsInRavYehudasGloss
