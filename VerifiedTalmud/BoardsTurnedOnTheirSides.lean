import VerifiedTalmud.Catalog
/-! 14b:11–13. A true flag marks a ruling of fit. The assignment follows the opening report of the dispute. Rav Naḥman’s answer in Sura agrees with Rav Huna. Holding the other two rulings fixed, only a change by Rav Huna would make all three declare it fit. -/
namespace Talmud.BoardsTurnedOnTheirSides
open Catalog

def paragraph11 : List String := ["אתמר", "הפכן", "על", "צידיהן", "רב", "הונא", "אמר", "פסולה", "ורב", "חסדא", "ורבה", "בר", "רב", "הונא", "אמרי", "כשרה"]
def paragraph12 : List String := ["איקלע", "רב", "נחמן", "לסורא", "עול", "לגביה", "רב", "חסדא", "ורבה", "בר", "רב", "הונא", "אמרי", "ליה", "הפכן", "על", "צידיהן", "מהו", "אמר", "להו", "פסולה", "נעשו", "כשפודין", "של", "מתכת"]
def paragraph13 : List String := ["אמר", "להו", "רב", "הונא", "לא", "אמרי", "לכו", "אמרי", "כוותי", "אמרו", "ליה", "ומי", "אמר", "לן", "מר", "טעמא", "ולא", "קבלינן", "מיניה", "אמר", "להו", "ומי", "בעיתו", "מינאי", "טעמא", "ולא", "אמרי", "לכו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev fitCount (huna hisda rabbah : Bool) : Nat := huna.toNat + hisda.toNat + rabbah.toNat

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 5).take 1 = ["הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 9).take 1 = ["חסדא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 10).take 4 = ["ורבה", "בר", "רב", "הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 18).take 1 = ["נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 12 = ["רב", "הונא", "אמר", "פסולה", "ורב", "חסדא", "ורבה", "בר", "רב", "הונא", "אמרי", "כשרה"]) ∧
    (fitCount false true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 34).take 7 = ["אמר", "להו", "פסולה", "נעשו", "כשפודין", "של", "מתכת"]) ∧
    (fitCount h true true = 3 ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BoardsTurnedOnTheirSides
