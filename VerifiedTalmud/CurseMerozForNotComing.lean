import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16a:6–7. Meroz, cursed in Judges 5:23 for not coming to battle when summoned, is the source. The flags mark that one was summoned and that one came: the ban falls on one summoned who did not come. Each rule counts once: ostracism, telling him it was a great man’s decree, excommunication, the ban on eating or standing near him, and detailing his sin in public, five in all. -/
namespace Talmud.CurseMerozForNotComing
open Catalog

def paragraph6 : List String := ["ומנלן", "דמשמתינן", "דכתיב", "(שופטים", "ה,", "כג)", "אורו", "מרוז", "דהכי", "סברא", "דגברא", "רבה", "דכתיב", "(שופטים", "ה,", "כג)", "אמר", "מלאך", "ה'", "ומנלן", "דמחרמינן", "דכתיב", "אורו", "ארור"]
def paragraph7 : List String := ["דאכיל", "ושתי", "בהדיה", "וקאי", "בארבע", "אמות", "דידיה", "דכתיב", "יושביה", "ומנלן", "דפרטינן", "חטאיה", "בציבורא", "דכתיב", "(שופטים", "ה,", "כג)", "כי", "לא", "באו", "לעזרת", "ה'"]

def words : List String := paragraph6 ++ paragraph7
abbrev banned (summoned came : Bool) : Bool := summoned && !came
abbrev cursed : Person := «meroz»
abbrev derivations (a b c d e : Nat) : Nat := a + b + c + d + e

def inPassage (p : Person) : Bool :=
  if p = «meroz» then decide ((words.drop 7).take 1 = ["מרוז"]) else
  false

theorem textualCase  :
    (inPassage «meroz» = true ∧
     (words.drop 6).take 6 = ["אורו", "מרוז", "דהכי", "סברא", "דגברא", "רבה"]) ∧
    (cursed = «meroz» ∧ banned true false = true ∧ banned true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c d e : Nat) :
    (inPassage «meroz» = true ∧
     (words.drop 33).take 4 = ["ומנלן", "דפרטינן", "חטאיה", "בציבורא"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → derivations a b c d e = 5) := by
  refine ⟨by decide, ?_⟩
  unfold derivations
  omega

end Talmud.CurseMerozForNotComing
