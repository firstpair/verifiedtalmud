import VerifiedTalmud.Catalog
/-! 18a:1–2. The flag says whether it is Shabbat. The difference is intimacy. -/
namespace Talmud.OnenExemptFromMitzvot
open Catalog

def paragraph1 : List String := ["ואין", "מברכין", "עליו", "ואין", "מזמנין", "עליו", "ופטור", "מקריאת", "שמע", "ומן", "התפלה", "ומן", "התפילין", "ומכל", "מצות", "האמורות", "בתורה", "ובשבת", "מיסב", "ואוכל", "בשר", "ושותה", "יין", "ומברך", "ומזמן", "ומברכין", "עליו", "ומזמנין", "עליו", "וחייב", "בכל", "המצות", "האמורות", "בתורה.", "רשב\"ג", "אומר", "מתוך", "שנתחייב", "באלו", "נתחייב", "בכולן"]
def paragraph2 : List String := ["וא\"ר", "יוחנן", "מאי", "בינייהו", "תשמיש", "המטה", "איכא", "בינייהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev exempt3740 (shabbat : Bool) : Bool := !shabbat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 41).take 2 = ["וא\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 5 = ["ופטור", "מקריאת", "שמע", "ומן", "התפלה"]) ∧
    (exempt3740 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 43).take 6 = ["מאי", "בינייהו", "תשמיש", "המטה", "איכא", "בינייהו"]) ∧
    (exempt3740 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnenExemptFromMitzvot
