import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16b:7. Rav Kahana transmits Rav Giddel in Rav’s name, Rav Tavyome in Shmuel’s name. Both concern an oath against a commandment. Model separate presumptions of an offering and of a negative precept. Removing either alone leaves the other question. Assume two independently applicable grounds of liability in a discretionary case. The reply assigns an exemption to each of the two questions without assigning priority among the reports. -/
namespace Talmud.TwoExemptionsForTheOath
open Catalog

def words : List String := ["ושאין", "נשבעין", "לעבור", "על", "המצות", "מהכא", "נפקא", "ליה", "מהתם", "נפקא", "ליה", "דתניא", "יכול", "נשבע", "לבטל", "את", "המצוה", "ולא", "ביטל", "יכול", "יהא", "חייב"]
def context16bp3 : List String := ["חומר", "בנדרים", "מבשבועות", "כיצד", "כו':", "רב", "כהנא", "מתני", "אמר", "רב", "גידל", "אמר", "רב", "ורב", "טביומי", "מתני", "אמר", "רב", "גידל", "אמר", "שמואל", "מניין", "שאין", "נשבעין", "לעבור", "על", "המצות", "תלמוד", "לומר", "לא", "יחל", "דברו", "דברו", "לא", "יחל", "אבל", "מיחל", "הוא", "לחפצי", "שמים"]
def context17ap1 : List String := ["תלמוד", "לומר", "להרע", "או", "להיטיב", "מה", "הטבה", "רשות", "אף", "הרעה", "רשות", "יצא", "נשבע", "לבטל", "את", "המצוה", "ולא", "ביטל", "שאין", "הרשות", "בידו"]
def context17ap2 : List String := ["חד", "קרא", "למיפטריה", "מקרבן", "שבועה", "וחד", "למיפטריה", "מן", "לאו", "דשבועה:"]


def remains (exemptOffering exemptWarning : Bool) := !exemptOffering || !exemptWarning

def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context16bp3.drop 5).take 2 = ["רב", "כהנא"]) else
  if p = «rav-giddel» then decide ((context16bp3.drop 9).take 2 = ["רב", "גידל"]) else
  if p = «rav» then decide ((context16bp3.drop 11).take 2 = ["אמר", "רב"]) else
  if p = «rebbi-tavyome» then decide ((context16bp3.drop 13).take 2 = ["ורב", "טביומי"]) else
  if p = «shmuel-(amora)» then decide ((context16bp3.drop 19).take 2 = ["אמר", "שמואל"]) else
  false

theorem twoReports (b : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rebbi-tavyome» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context17ap1.drop 11).take 10 = ["יצא", "נשבע", "לבטל", "את", "המצוה", "ולא", "ביטל", "שאין", "הרשות", "בידו"] ∧
     (words.drop 0).take 8 = ["ושאין", "נשבעין", "לעבור", "על", "המצות", "מהכא", "נפקא", "ליה"]) ∧
    (remains true b = !b ∧ remains b true = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem both (a b : Bool) :
    ((context17ap1.drop 11).take 10 = ["יצא", "נשבע", "לבטל", "את", "המצוה", "ולא", "ביטל", "שאין", "הרשות", "בידו"] ∧
     (context17ap2.drop 0).take 10 = ["חד", "קרא", "למיפטריה", "מקרבן", "שבועה", "וחד", "למיפטריה", "מן", "לאו", "דשבועה:"] ∧
     (words.drop 12).take 10 = ["יכול", "נשבע", "לבטל", "את", "המצוה", "ולא", "ביטל", "יכול", "יהא", "חייב"]) ∧
    (remains a b = false ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoExemptionsForTheOath
