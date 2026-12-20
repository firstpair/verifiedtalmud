import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20a:5. Distinguish ordinary contradiction from a second pair placing the first pair elsewhere. For Rabbi Abbahu only that second form can trigger the special sanction, and presence matters precisely then. The second account can still neutralize the first. Compare Rav Naḥman’s illustration of Bar Shatya and Rav Ashi’s qualification. With the competing accounts balanced, the stated property presumption still needs an independent prior title. -/
namespace Talmud.ContradictionWhenWitnessesAreAbsent
open Catalog

def words : List String := ["א\"ר", "אבהו", "אין", "מזימין", "את", "העדים", "אלא", "בפניהן", "ומכחישין", "את", "העדים", "שלא", "בפניהן", "והזמה", "שלא", "בפניהן", "נהי", "דהזמה", "לא", "הוי", "הכחשה", "מיהא", "הויא"]
def context20ap3 : List String := ["אלא", "אמר", "רב", "נחמן", "אוקי", "תרי", "להדי", "תרי", "ואוקי", "ממונא", "בחזקת", "מריה", "מידי", "דהוה", "אנכסי", "דבר", "שטיא", "דבר", "שטיא", "זבין", "נכסי", "אתו", "בי", "תרי", "אמרי", "כשהוא", "שוטה", "זבין", "ואתו", "בי", "תרי", "ואמרי", "כשהוא", "חלים", "זבין"]
def context20ap4 : List String := ["אמר", "רב", "אשי", "אוקי", "תרי", "להדי", "תרי", "ואוקי", "ממונא", "בחזקת", "בר", "שטיא", "ולא", "אמרן", "אלא", "דאית", "ליה", "חזקה", "דאבהתיה", "אבל", "לית", "ליה", "חזקה", "דאבהתיה", "אמרינן", "כשהוא", "שוטה", "זבן", "וכשהוא", "שוטה", "זבין"]


def sanction (alibi present : Bool) := alibi && present
def rebut (ordinary alibi : Bool) := ordinary || alibi
def relyOnPossession (prior saleTestimony rebutted : Bool) :=
  prior && (!saleTestimony || rebutted)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 2 = ["א\"ר", "אבהו"]) else
  if p = «bar-shatya» then decide ((context20ap3.drop 17).take 4 = ["דבר", "שטיא", "זבין", "נכסי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context20ap3.drop 1).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rav-ashi» then decide ((context20ap4.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem personalConsequence (a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 2).take 6 = ["אין", "מזימין", "את", "העדים", "אלא", "בפניהן"] ∧
     (words.drop 8).take 5 = ["ומכחישין", "את", "העדים", "שלא", "בפניהן"]) ∧
    (sanction a true ≠ sanction a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem residualEffect (p : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «bar-shatya» = true ∧
     inPassage «rav-ashi» = true ∧
     (context20ap4.drop 15).take 4 = ["דאית", "ליה", "חזקה", "דאבהתיה"] ∧
     (words.drop 13).take 10 = ["והזמה", "שלא", "בפניהן", "נהי", "דהזמה", "לא", "הוי", "הכחשה", "מיהא", "הויא"]) ∧
    (sanction true false = false ∧ relyOnPossession p true (rebut false true) = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ContradictionWhenWitnessesAreAbsent
