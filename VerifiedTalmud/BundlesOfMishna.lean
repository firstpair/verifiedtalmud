import VerifiedTalmud.Catalog
/-! 42a:6. The first flag marks a store of Mishna, the second keen reasoning. Reasoning without the bundles of Mishna is not enough. The chain runs Rabbi Aḥa bar Ḥanina, Rabbi Asi, Rabbi Yoḥanan. Rav Yosef, master of the tannaitic sources, applied the verse to himself alone. -/
namespace Talmud.BundlesOfMishna
open Catalog

def words : List String := ["(משלי", "כד,", "ו)", "כי", "בתחבולות", "תעשה", "לך", "מלחמה", "א\"ר", "אחא", "בר", "חנינא", "א\"ר", "אסי", "א\"ר", "יוחנן", "במי", "אתה", "מוצא", "מלחמתה", "של", "תורה", "במי", "שיש", "בידו", "חבילות", "של", "משנה", "קרי", "רב", "יוסף", "אנפשיה", "(משלי", "יד,", "ד)", "ורב", "תבואות", "בכח", "שור:"]

abbrev torahWarrior (mishnaBundles sharpReasoning : Bool) : Bool := mishnaBundles
abbrev appliesOxVerse (p : Person) : Bool := decide (p = «rav-yosef-b-chiyya»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 9).take 3 = ["אחא", "בר", "חנינא"]) else
  if p = «rabbi-assi» then decide ((words.drop 12).take 2 = ["א\"ר", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 29).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 22).take 6 = ["במי", "שיש", "בידו", "חבילות", "של", "משנה"]) ∧
    (torahWarrior true s = true ∧ torahWarrior false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 28).take 4 = ["קרי", "רב", "יוסף", "אנפשיה"]) ∧
    (appliesOxVerse «rav-yosef-b-chiyya» = true ∧ ∀ p : Person, appliesOxVerse p = true → p = «rav-yosef-b-chiyya») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

end Talmud.BundlesOfMishna
