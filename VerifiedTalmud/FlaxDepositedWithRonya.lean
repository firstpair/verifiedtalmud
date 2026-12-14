import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 93b:12–13. The flax was taken by force; the second flag is that the thief was later identified. Aivu, the depositor, has no catalog entry. An unpaid bailee may swear or go to law with the thief; a paid one goes to law and does not swear. -/
namespace Talmud.FlaxDepositedWithRonya
open Catalog

def paragraph12 : List String := ["איבו", "אפקיד", "כיתנא", "בי", "רוניא", "אזל", "שבו", "שמטיה", "מיניה", "לסוף", "הוכר", "הגנב", "אתא", "לקמיה", "דרב", "נחמן", "חייביה", "לימא", "פליגא", "דרב", "הונא", "בר", "אבין"]
def paragraph13 : List String := ["דשלח", "רב", "הונא", "בר", "אבין", "נגנבה", "באונס", "ואח\"כ", "הוכר", "הגנב", "אם", "שומר", "חנם", "הוא", "רצה", "נשבע", "רצה", "עושה", "עמו", "דין", "אם", "שומר", "שכר", "הוא", "עושה", "עמו", "דין", "ואינו", "נשבע"]

def words : List String := paragraph12 ++ paragraph13
abbrev baileeLiable (takenByForce thiefIdentified : Bool) := !takenByForce || thiefIdentified
abbrev choices (paid : Bool) : Nat := if paid then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «ronya» then decide ((words.drop 4).take 1 = ["רוניא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 14).take 2 = ["דרב", "נחמן"]) else
  if p = «rav-huna-b-avin» then decide ((words.drop 20).take 3 = ["הונא", "בר", "אבין"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «ronya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna-b-avin» = true ∧
     (words.drop 9).take 8 = ["לסוף", "הוכר", "הגנב", "אתא", "לקמיה", "דרב", "נחמן", "חייביה"]) ∧
    (baileeLiable true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «ronya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna-b-avin» = true ∧
     (words.drop 33).take 10 = ["אם", "שומר", "חנם", "הוא", "רצה", "נשבע", "רצה", "עושה", "עמו", "דין"]) ∧
    (choices false = 2 ∧ choices true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlaxDepositedWithRonya
