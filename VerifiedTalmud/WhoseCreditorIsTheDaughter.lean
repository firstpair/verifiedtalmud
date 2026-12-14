import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 69a:12–13. A creditor of the father collects from his heirs only with an oath. The second flag records that the payer is himself a brother. Grade 2 is intermediate land and grade 3 inferior land. Mar son of Rav Ashi is a brother; the son of Rav Sama is a brother’s orphan. The Ravina who ruled is not identified here. -/
namespace Talmud.WhoseCreditorIsTheDaughter
open Catalog

def paragraph12 : List String := ["והשתא", "דאמרת", "בעלת", "חוב", "הויא", "דאבא", "או", "דאחי", "למאי", "נפקא", "מינה", "למיגבא", "לבינונית", "שלא", "בשבועה", "וזיבורית", "בשבועה"]
def paragraph13 : List String := ["מאי", "תא", "שמע", "דרבינא", "אגביה", "לברתיה", "דרב", "אשי", "ממר", "בריה", "דרב", "אשי", "בינונית", "ושלא", "בשבועה", "מבריה", "דרב", "סמא", "בריה", "דרב", "אשי", "זבורית", "בשבועה"]

def words : List String := paragraph12 ++ paragraph13
abbrev needsOath (creditorOfBrothers payerIsBrother : Bool) := !(creditorOfBrothers && payerIsBrother)
abbrev grade (creditorOfBrothers payerIsBrother : Bool) : Nat := if creditorOfBrothers && payerIsBrother then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 22).take 3 = ["לברתיה", "דרב", "אשי"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 25).take 4 = ["ממר", "בריה", "דרב", "אשי"]) else
  if p = «rav-sama-b-rav-ashi» then decide ((words.drop 33).take 5 = ["דרב", "סמא", "בריה", "דרב", "אשי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rav-sama-b-rav-ashi» = true ∧
     (words.drop 11).take 6 = ["למיגבא", "לבינונית", "שלא", "בשבועה", "וזיבורית", "בשבועה"]) ∧
    (needsOath c true = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rav-sama-b-rav-ashi» = true ∧
     (words.drop 29).take 3 = ["בינונית", "ושלא", "בשבועה"]) ∧
    (grade true true = 2 ∧ needsOath true true = false ∧ grade true false = 3 ∧ needsOath true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoseCreditorIsTheDaughter
