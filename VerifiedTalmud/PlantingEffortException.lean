import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 79a:6. Rav Pappa distinguishes seeds carried to sow from a plant already sown in answering the comparison with fertilizer.
MODEL: Use the five-seed opinion and count fertilizer in single-plant portions. These are counts of different units, not weights or a general processing rule.
-/
namespace Talmud.PlantingEffortException
open Catalog

def test (v : Person) (sown : Prop) (n : Nat) := v=«rav-pappa» ∧ ((sown ∧ 1≤n) ∨ (¬sown ∧ 5≤n))

def attribution6 : List String := ["והרי", "זרעוני", "גינה", "דמקמי", "דזרעינהו", "תנן", "זרעוני", "גינה", "פחות", "מכגרוגרת", "רבי", "יהודה", "בן", "בתירא", "אומר", "חמשה", "ואילו", "בתר", "דזרעינהו", "תנן", "זבל", "וחול", "הדק", "כדי", "לזבל", "בו", "קלח", "של", "כרוב", "דברי", "רבי", "עקיבא", "וחכמים", "אומרים", "כדי", "לזבל", "כרישא", "הא", "איתמר", "עלה", "אמר", "רב", "פפא", "הא", "דזריע", "הא", "דלא", "זריע", "לפי", "שאין", "אדם", "טורח", "להוציא", "נימא", "אחת", "לזריעה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((attribution6.drop 10).take 4 = ["רבי", "יהודה", "בן", "בתירא"]) else
  if p = «rabbi-akiva» then decide ((attribution6.drop 30).take 2 = ["רבי", "עקיבא"]) else
  false

theorem criterion (n : Nat) :
    (participant «rabbi-yehudah-b-betera-(i)» = true ∧
     participant «rabbi-akiva» = true) ∧
    (test «rav-pappa» True n ∧ ¬test «rav-pappa» False n ↔ 0<n ∧ n≤4) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (n k : Nat) (_h : test «rav-pappa» True n) :
    (participant «rabbi-yehudah-b-betera-(i)» = true ∧
     participant «rabbi-akiva» = true) ∧
    (test «rav-pappa» False (n+k) ↔ 5-n≤k) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.PlantingEffortException
