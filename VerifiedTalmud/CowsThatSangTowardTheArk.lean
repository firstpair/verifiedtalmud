import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24b:14. The flags mark that the cows turned toward the Ark and that they sang. Rav’s reading, reported by Rav Zutra bar Toviya, requires both; Rabbi Yoḥanan’s requires only the song. Rabbi Meir, cited by abbreviation, is not linked. Rabbi Yoḥanan’s reading makes one claim, that they sang; Rav’s reading adds that they turned their faces toward the Ark. -/
namespace Talmud.CowsThatSangTowardTheArk
open Catalog

def words : List String := ["(שמואל", "א", "ו,", "יב)", "וישרנה", "הפרות", "בדרך", "על", "דרך", "בית", "שמש", "וגו'", "מאי", "וישרנה", "א\"ר", "יוחנן", "משום", "ר\"מ", "שאמרו", "שירה", "ורב", "זוטרא", "בר", "טוביה", "אמר", "רב", "שישרו", "פניהם", "כנגד", "ארון", "ואמרו", "שירה"]

abbrev zutraReading (facedArk sang : Bool) := facedArk && sang
abbrev yohananReading (facedArk sang : Bool) := sang || (facedArk && sang)
abbrev claims (base added : Nat) : Nat := base + added

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 3 = ["א\"ר", "יוחנן", "משום"]) else
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 20).take 4 = ["ורב", "זוטרא", "בר", "טוביה"]) else
  if p = «rav» then decide ((words.drop 23).take 3 = ["טוביה", "אמר", "רב"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 26).take 6 = ["שישרו", "פניהם", "כנגד", "ארון", "ואמרו", "שירה"]) ∧
    (zutraReading f s = true → yohananReading f s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (b a : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 4 = ["שאמרו", "שירה", "ורב", "זוטרא"]) ∧
    (b = 1 → a = 1 → claims b a = 2) := by
  refine ⟨by decide, ?_⟩
  unfold claims
  omega

end Talmud.CowsThatSangTowardTheArk
