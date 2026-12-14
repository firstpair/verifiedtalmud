import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16a:7–8. The flags mark the reason “we are like the dead before You” and graves of Jews. On the other reason the dead pray for us, which needs Jewish graves; so graves of gentiles serve only on the first reason. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. One derives it from instruction (hora’a) to Israel, the other from fear (mora) to the nations: one explanation each. -/
namespace Talmud.CemeteryVisitAndGentileGraves
open Catalog

def paragraph7 : List String := ["למה", "יוצאין", "לבית", "הקברות", "פליגי", "בה", "ר'", "לוי", "בר", "חמא", "ור'", "חנינא", "חד", "אמר", "הרי", "אנו", "חשובין", "לפניך", "כמתים", "וחד", "אמר", "כדי", "שיבקשו", "עלינו", "מתים", "רחמים", "מאי", "בינייהו", "איכא", "בינייהו", "קברי", "עכו\"ם"]
def paragraph8 : List String := ["מאי", "(דברי", "הימים", "ב", "ג,", "א)", "הר", "המוריה", "פליגי", "בה", "ר'", "לוי", "בר", "חמא", "ור'", "חנינא", "חד", "אמר", "הר", "שיצא", "ממנו", "הוראה", "לישראל", "וחד", "אמר", "הר", "שיצא", "ממנו", "מורא", "לעובדי", "כוכבים:"]

def words : List String := paragraph7 ++ paragraph8
abbrev visitServes (likeTheDead jewishGraves : Bool) : Bool := likeTheDead || jewishGraves
abbrev explanations (a b : Nat) : Nat := a + b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi-b-hama» then decide ((words.drop 7).take 3 = ["לוי", "בר", "חמא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 11).take 2 = ["חנינא", "חד"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-levi-b-hama» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 26).take 5 = ["מאי", "בינייהו", "איכא", "בינייהו", "קברי"]) ∧
    (visitServes v false = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-levi-b-hama» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 48).take 7 = ["חד", "אמר", "הר", "שיצא", "ממנו", "הוראה", "לישראל"]) ∧
    (a = 1 → b = 1 → explanations a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold explanations
  omega

end Talmud.CemeteryVisitAndGentileGraves
