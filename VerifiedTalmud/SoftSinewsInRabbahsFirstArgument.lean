import VerifiedTalmud.Catalog
/-! 76b:21. The citation continues on 77a. Model Rabbah’s first argument from Rabbi Yoḥanan by counting the still-soft sinews with the flesh. The argument is subsequently challenged. Assume the currently soft tissue counts under the proposed comparison. At exact equality any positive added coverage supplies a strict majority. -/
namespace Talmud.SoftSinewsInRabbahsFirstArgument
open Catalog

def words : List String := ["הנהו", "גידין", "רכין", "דאתו", "לקמיה", "דרבה", "אמר", "רבה", "למאי", "ליחוש", "להו", "חדא", "דאמר", "ר'", "יוחנן", "גידין", "שסופן", "להקשות"]

abbrev majority163 (flesh sinew total : Nat) := total < 2 * (flesh + sinew)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 7).take 1 = ["רבה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוחנן"]) else
  false

theorem textualCase (f s t : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["הנהו", "גידין", "רכין", "דאתו", "לקמיה", "דרבה"] ∧
     (words.drop 11).take 7 = ["חדא", "דאמר", "ר'", "יוחנן", "גידין", "שסופן", "להקשות"]) ∧
    ((majority163 f s t ∧ ¬ majority163 f 0 t) ↔ 2*f ≤ t ∧ t < 2*f + 2*s) := by
  refine ⟨by decide, ?_⟩
  unfold majority163
  omega

theorem consequence (f s t : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 3 = ["גידין", "שסופן", "להקשות"]) ∧
    (2*f = t → (majority163 f s t ↔ 0 < s)) := by
  refine ⟨by decide, ?_⟩
  unfold majority163
  omega

end Talmud.SoftSinewsInRabbahsFirstArgument
