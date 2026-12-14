import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 29a:2–3. The flags mark an animal kept guarded for the offering and one set aside for an idol. Read alone, the verse would require every offering to be guarded. Rav Tovi bar Mattana is taken to be the catalog’s Rav Toviya bar Mattana. The verse means “to Me” and not to another master, so only setting aside for idolatry disqualifies, and an unguarded weak lamb remains fit. -/
namespace Talmud.GuardedForMeNotForAnotherMaster
open Catalog

def paragraph2 : List String := ["אמר", "רב", "טובי", "בר", "מתנה", "א\"ר", "יאשיה", "מנין", "למוקצה", "מן", "התורה", "שנאמר", "(במדבר", "כח,", "ב)", "תשמרו", "להקריב", "לי", "במועדו", "כל", "שעושין", "לו", "שימור"]
def paragraph3 : List String := ["מתקיף", "לה", "אביי", "אלא", "מעתה", "אייתית", "אימרא", "דצומא", "ולא", "עביד", "ליה", "שימור", "ה\"נ", "דלא", "חזו", "להקרבה", "[א\"ל]", "אנא", "תשמרו", "להקריב", "לי", "במועדו", "קאמינא", "לי", "ולא", "לאדון", "אחר", "ואיזהו", "אחר", "שמקריבין", "לו", "הוי", "אומר", "זו", "עבודת", "כוכבים"]

def words : List String := paragraph2 ++ paragraph3
abbrev unfitFirstReading (guarded forIdol : Bool) := !guarded || forIdol
abbrev unfitFinal (guarded forIdol : Bool) := forIdol

def inPassage (p : Person) : Bool :=
  if p = «rav-toviya-b-mattana» then decide ((words.drop 1).take 4 = ["רב", "טובי", "בר", "מתנה"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 5).take 2 = ["א\"ר", "יאשיה"]) else
  if p = «abaye» then decide ((words.drop 23).take 3 = ["מתקיף", "לה", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-toviya-b-mattana» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 19).take 4 = ["כל", "שעושין", "לו", "שימור"]) ∧
    (unfitFirstReading false false = true ∧ unfitFirstReading true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rav-toviya-b-mattana» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 46).take 4 = ["לי", "ולא", "לאדון", "אחר"]) ∧
    (unfitFinal false false = false ∧ unfitFinal g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GuardedForMeNotForAnotherMaster
