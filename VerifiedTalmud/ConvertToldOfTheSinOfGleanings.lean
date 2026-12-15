import VerifiedTalmud.Catalog
/-! 47b:6. The first flag says the thief is a descendant of Noah, the second that he took less than a peruta. Such a person is executed even for that, so the convert is told that his sins regarding the poor’s gifts are now lighter. Rabbi Ḥiyya bar Abba reports this from Rabbi Yoḥanan. The first flag says the thief is a descendant of Noah, the second that he returned what he took. For a descendant of Noah restitution does not avoid the penalty; for a Jew it does. -/
namespace Talmud.ConvertToldOfTheSinOfGleanings
open Catalog

def words : List String := ["ומודיעים", "אותו", "עון", "לקט", "שכחה", "ופאה", "ומעשר", "עני:", "מ\"ט", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "בן", "נח", "נהרג", "על", "פחות", "משוה", "פרוטה", "ולא", "ניתן", "להשבון"]

abbrev executed (noahide lessThanPeruta : Bool) : Bool := noahide && lessThanPeruta
abbrev restitutionAvoids (noahide returned : Bool) : Bool := !noahide && returned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 10).take 3 = ["חייא", "בר", "אבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 15).take 7 = ["בן", "נח", "נהרג", "על", "פחות", "משוה", "פרוטה"]) ∧
    (executed true s = s ∧ executed false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 22).take 3 = ["ולא", "ניתן", "להשבון"]) ∧
    (restitutionAvoids true r = false ∧ restitutionAvoids false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ConvertToldOfTheSinOfGleanings
