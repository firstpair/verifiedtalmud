import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 98b:4-6. Abaye adduces study and kindness. Rabba fears a possible intervening sin, as in the interpretation of Jacob’s fear.
MODEL: Follow the bracketed reading Rabbah. Compare prima facie grounds with assurance after excluding a possible defeater. Fear does not establish actual sin.
-/
namespace Talmud.ProtectionDefeater
open Catalog

def test (v : Person) (torah kindness risk : Prop) := v=«abaye» ∧ torah ∧ kindness ∨ v=«rabbah-b-nachmani» ∧ torah ∧ kindness ∧ ¬risk

def attribution4 : List String := ["אמר", "ליה", "אביי", "(לרבא)", "[לרבה]", "מאי", "טעמא", "אילימא", "משום", "חבלו", "של", "משיח", "והתניא", "שאלו", "תלמידיו", "את", "רבי", "אלעזר", "מה", "יעשה", "אדם", "וינצל", "מחבלו", "של", "משיח", "יעסוק", "בתורה", "ובגמילות", "חסדים", "ומר", "הא", "תורה", "והא", "גמילות", "חסדים"]
def attribution5 : List String := ["אמר", "[ליה]", "שמא", "יגרום", "החטא", "כדר'", "יעקב", "בר", "אידי", "דר'", "יעקב", "בר", "אידי", "רמי", "כתיב", "(בראשית", "כח,", "טו)", "הנה", "אנכי", "עמך", "ושמרתיך", "בכל", "אשר", "תלך", "וכתיב", "(בראשית", "לב,", "ח)", "ויירא", "יעקב", "מאד", "וייצר", "לו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution4.drop 16).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((attribution5.drop 10).take 4 = ["יעקב", "בר", "אידי", "רמי"]) else
  if p = «jacob» then decide ((attribution5.drop 29).take 2 = ["ויירא", "יעקב"]) else
  false

theorem criterion (t k r : Prop) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yaakov-b-idi» = true ∧
     participant «jacob» = true) ∧
    (test «abaye» t k r ∧ ¬test «rabbah-b-nachmani» t k r ↔ t ∧ k ∧ r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«abaye»,«rabbah-b-nachmani»] at * <;> grind

theorem boundary (t k r : Prop) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yaakov-b-idi» = true ∧
     participant «jacob» = true) ∧
    (¬test «abaye» t k r → (¬test «rabbah-b-nachmani» t k r ∧ ¬test «rabbah-b-nachmani» t k False)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«abaye»,«rabbah-b-nachmani»] at * <;> grind

end Talmud.ProtectionDefeater
