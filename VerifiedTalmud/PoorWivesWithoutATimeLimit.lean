import VerifiedTalmud.Catalog
/-! 71a:10. The first flag says the women are poor, the second that he set a time limit. For poor women, without a limit he must divorce her and pay her marriage contract. Rabbi Yosei of the mishna is Rabbi Yosei ben Ḥalafta. The first flag says she made the vow herself, the second that the husband ratified it. If she vowed and he did not ratify it, she “put her finger between her teeth” and he is not liable. -/
namespace Talmud.PoorWivesWithoutATimeLimit
open Catalog

def words : List String := ["וסבר", "רבי", "יוסי", "היא", "נתנה", "והתנן", "רבי", "יוסי", "אומר", "בעניות", "שלא", "נתן", "קצבה"]

abbrev mustDivorce (poor limitSet : Bool) := poor && !limitSet
abbrev husbandLiable (sheVowed ratified : Bool) := !sheVowed || ratified

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 4 = ["וסבר", "רבי", "יוסי", "היא"]) else
  false

theorem textualCase (p l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 4 = ["בעניות", "שלא", "נתן", "קצבה"]) ∧
    (mustDivorce p l = true ↔ p = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 2 = ["היא", "נתנה"]) ∧
    (husbandLiable s r = false ↔ s = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.PoorWivesWithoutATimeLimit
