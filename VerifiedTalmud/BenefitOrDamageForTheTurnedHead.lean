import VerifiedTalmud.Catalog
/-! 21b:4–6. The flag says the view is Rabbi Yosei’s; the numbers are the benefit the owner gained and the damage done. The first tanna has the owner pay the benefit, Rabbi Yosei the damage. The later answer locates the dispute in the case argued by Ilfa and Rabbi Oshaya; under the first reading, a benefit of 2 against damage of 5 still costs the owner 2, not 5. -/
namespace Talmud.BenefitOrDamageForTheTurnedHead
open Catalog

def paragraph4 : List String := ["ר'", "יוסי", "היינו", "תנא", "קמא", "אלא", "מחזרת", "איכא", "בינייהו", "ת\"ק", "סבר", "מחזרת", "נמי", "משלם", "מה", "שנהנית", "ורבי", "יוסי", "סבר", "משלמת", "מה", "שהזיקה"]
def paragraph5 : List String := ["לא", "דכולי", "עלמא", "מחזרת", "אי", "כרב", "אי", "כשמואל", "והכא", "בביער", "בשדה", "אחר", "קא", "מיפלגי", "מר", "סבר", "(שמות", "כב,", "ד)", "ובער", "בשדה", "אחר", "ולא", "ברה\"ר", "ומר", "סבר", "ובער", "בשדה", "אחר", "ולא", "ברשות", "המזיק"]
def paragraph6 : List String := ["ברשות", "המזיק", "לימא", "פירך", "ברשותי", "מאי", "בעי", "אלא", "דאילפא", "ורבי", "אושעיא", "איכא", "בינייהו:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev payment (yoseiView : Bool) (benefit damage : Nat) : Nat := if yoseiView then damage else benefit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["ר'", "יוסי", "היינו"]) else
  if p = «ilfa» then decide ((words.drop 62).take 1 = ["דאילפא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 63).take 2 = ["ורבי", "אושעיא"]) else
  false

theorem textualCase (b d : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «ilfa» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 11).take 11 = ["מחזרת", "נמי", "משלם", "מה", "שנהנית", "ורבי", "יוסי", "סבר", "משלמת", "מה", "שהזיקה"]) ∧
    (payment true b d = d ∧ payment false b d = b) := by
  refine ⟨by decide, ?_⟩
  simp [payment]

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «ilfa» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 62).take 4 = ["דאילפא", "ורבי", "אושעיא", "איכא"]) ∧
    (payment false 2 5 = 2 ∧ payment true 2 5 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenefitOrDamageForTheTurnedHead
