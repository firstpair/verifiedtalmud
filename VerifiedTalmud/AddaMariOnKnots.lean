import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.AddaMariOnEnforcement
/-! 66b:7. Compare bar Barukh and bar Avin in Shabbat with Moed Katan 16a. Both patronymics agree in sequence, even though the interior given names are different. Distinct index entries preserve the readings. Number the four roles from zero. Compare the indexed readings of Adda Mari on enforcement and on knots. The identity of the two outer names does not determine the middle of the chain. -/
namespace Talmud.AddaMariOnKnots
open Catalog

def words : List String := ["גמ׳", "מאי", "קשרים", "אמר", "אדא", "מרי", "אמר", "רב", "נחמן", "בר", "ברוך", "אמר", "רב", "אשי", "בר", "אבין", "אמר", "רב", "יהודה", "קשורי", "פואה"]


def speakers : List Person := [«adda-mari-reporter»,«rav-nahman-bar-barukh»,«rav-ashi-bar-avin»,«rav-yehudah-b-yechezkel»]
def firstPatronymic := (words.drop 9).take 2
def secondPatronymic := (words.drop 14).take 2
def parallels := AddaMariOnEnforcement.speakers
def sameAt (i : Nat) := speakers[i]? = parallels[i]?

def inPassage (p : Person) : Bool :=
  if p = «adda-mari-reporter» then decide ((words.drop 4).take 2 = ["אדא", "מרי"]) else
  if p = «rav-nahman-bar-barukh» then decide ((words.drop 7).take 4 = ["רב", "נחמן", "בר", "ברוך"]) else
  if p = «rav-ashi-bar-avin» then decide ((words.drop 12).take 4 = ["רב", "אשי", "בר", "אבין"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 16).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem sameFathersNames :
    (inPassage «adda-mari-reporter» = true ∧
     inPassage «rav-nahman-bar-barukh» = true ∧
     inPassage «rav-ashi-bar-avin» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 1).take 20 = ["מאי", "קשרים", "אמר", "אדא", "מרי", "אמר", "רב", "נחמן", "בר", "ברוך", "אמר", "רב", "אשי", "בר", "אבין", "אמר", "רב", "יהודה", "קשורי", "פואה"]) ∧
    (firstPatronymic = AddaMariOnEnforcement.firstPatronymic ∧ secondPatronymic = AddaMariOnEnforcement.secondPatronymic ∧ speakers[1]? ≠ parallels[1]? ∧ speakers[2]? ≠ parallels[2]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem agreementByPosition (i : Nat) :
    (inPassage «adda-mari-reporter» = true ∧
     inPassage «rav-nahman-bar-barukh» = true ∧
     inPassage «rav-ashi-bar-avin» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 4).take 15 = ["אדא", "מרי", "אמר", "רב", "נחמן", "בר", "ברוך", "אמר", "רב", "אשי", "בר", "אבין", "אמר", "רב", "יהודה"]) ∧
    (i < 4 → (sameAt i ↔ i = 0 ∨ i = 3)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases4 with rfl|rfl|rfl|rfl <;> unfold sameAt <;> decide

end Talmud.AddaMariOnKnots
