import VerifiedTalmud.Catalog
/-! 19b:6. The first flag marks green blood seen from her body, the second Rabbi Meir’s view as Rabbi Yoḥanan explains it. Rabbi Meir followed Akavya ben Mahalalel and declared it impure; the Rabbis do not. A green stain found on a garment is not impure even for Rabbi Meir, since its colour shows it did not come from her body. -/
namespace Talmud.GreenBloodFromTheBody
open Catalog

def words : List String := ["א\"ר", "יוחנן", "ירד", "ר\"מ", "לשיטת", "עקביא", "בן", "מהללאל", "וטימא", "וה\"ק", "להו", "לרבנן", "נהי", "דהיכא", "דקא", "משכחת", "כתם", "ירוק", "אמנא", "לא", "מטמאיתו", "היכא", "דקחזיא", "דם", "ירוק", "מגופה", "תטמא"]

abbrev impureGreen (fromBody meirView : Bool) : Bool := fromBody && meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["ר\"מ"]) else
  if p = «akavyah-b-mahalalel» then decide ((words.drop 5).take 3 = ["עקביא", "בן", "מהללאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «akavyah-b-mahalalel» = true ∧
     (words.drop 4).take 5 = ["לשיטת", "עקביא", "בן", "מהללאל", "וטימא"]) ∧
    (impureGreen true true = true ∧ impureGreen true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «akavyah-b-mahalalel» = true ∧
     (words.drop 16).take 5 = ["כתם", "ירוק", "אמנא", "לא", "מטמאיתו"]) ∧
    (impureGreen false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.GreenBloodFromTheBody
