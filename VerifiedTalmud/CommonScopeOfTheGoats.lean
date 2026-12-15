import VerifiedTalmud.Catalog
/-! 9a:3–5. Model Rabbi Meir’s common domain, leaving individual awareness conditions aside. The juxtaposition excludes other offenses for both Yom Kippur goats. Record the named pair for absence of awareness at both ends. Membership here describes the citation only. -/
namespace Talmud.CommonScopeOfTheGoats
open Catalog

def paragraph3 : List String := ["האי", "שעירי", "הרגלים", "ושעירי", "ראשי", "חדשים", "מכפרין", "סבר", "לה", "כר\"מ", "דאמר", "כל", "השעירים", "כפרתן", "שוה", "על", "טומאת", "מקדש", "וקדשיו"]
def paragraph4 : List String := ["אלא", "למאי", "הלכתא", "איתקש", "חיצון", "לפנימי", "מה", "פנימי", "אינו", "מכפר", "בשאר", "עבירות", "אף", "חיצון", "אינו", "מכפר", "בשאר", "עבירות:"]
def paragraph5 : List String := ["על", "שאין", "בה", "ידיעה", "בתחלה", "ולא", "בסוף", "שעירי", "רגלים", "ושעירי", "ראשי", "חדשים", "מכפרין", "דברי", "ר'", "יהודה:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
inductive Goat where | inner | outer | festival | newMoon deriving DecidableEq
open Goat
abbrev shared (_ : Goat) (sanctuary : Bool) := sanctuary
abbrev listed (g : Goat) := g = festival ∨ g = newMoon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 1 = ["כר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 51).take 2 = ["ר'", "יהודה:"]) else
  false

theorem textualCase (g : Goat) (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 8 = ["כל", "השעירים", "כפרתן", "שוה", "על", "טומאת", "מקדש", "וקדשיו"] ∧
     (words.drop 25).take 12 = ["מה", "פנימי", "אינו", "מכפר", "בשאר", "עבירות", "אף", "חיצון", "אינו", "מכפר", "בשאר", "עבירות:"]) ∧
    (shared g s = shared outer s ∧ shared inner false = false ∧ shared outer false = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl,rfl⟩

theorem consequence (g : Goat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 37).take 16 = ["על", "שאין", "בה", "ידיעה", "בתחלה", "ולא", "בסוף", "שעירי", "רגלים", "ושעירי", "ראשי", "חדשים", "מכפרין", "דברי", "ר'", "יהודה:"]) ∧
    (listed g ↔ g ≠ inner ∧ g ≠ outer) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.CommonScopeOfTheGoats
