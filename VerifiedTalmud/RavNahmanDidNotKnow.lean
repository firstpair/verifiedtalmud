import VerifiedTalmud.Catalog
/-! 66a:6. Both: how the mishna is taught and what the halakha is. The number is the count of such answers. Rav Naḥman is taken to be Rav Naḥman bar Ya'akov. Rava asked and Rav Naḥman answered; they are different Sages. -/
namespace Talmud.RavNahmanDidNotKnow
open Catalog

def words : List String := ["גמ׳", "אמר", "ליה", "רבא", "לרב", "נחמן", "היכי", "תנן", "אמר", "ליה", "לא", "ידענא", "הילכתא", "מאי", "אמר", "ליה", "לא", "ידענא"]

abbrev unknowns : Nat := 2
abbrev questioner : Person := «rava»
abbrev answerer : Person := «rav-nachman-b-yaakov»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 10).take 2 = ["לא", "ידענא"]) ∧
    (unknowns + n = 2 + n) := by
  refine ⟨by decide, ?_⟩
  unfold unknowns
  omega

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 1).take 5 = ["אמר", "ליה", "רבא", "לרב", "נחמן"]) ∧
    (questioner = «rava» ∧ answerer = «rav-nachman-b-yaakov» ∧ questioner ≠ answerer) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavNahmanDidNotKnow
