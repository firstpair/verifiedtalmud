import VerifiedTalmud.Catalog
/-! 100b:2–3. The mishna speaks of a slave, not a garment. The first flag says the claim was a slave with his garment, the second that the seller admitted only part. Rabbi Hoshaya is taken to be rabbi-oshaya, whose entry carries the spelling רבי הושעיא. An oath follows only when the claim included the accessory and the admission concerned it; Rav Pappa then explains the garment as a cloak of the slave’s size. -/
namespace Talmud.SlaveWithHisGarment
open Catalog

def paragraph2 : List String := ["קשיא", "ליה", "לרבי", "הושעיא", "מידי", "כסות", "קתני", "עבד", "קתני"]
def paragraph3 : List String := ["אלא", "א\"ר", "הושעיא", "כגון", "שטענו", "עבד", "בכסותו", "ושדה", "בעומריה", "ואכתי", "כסות", "מה", "שטענו", "לא", "הודה", "לו", "ומה", "שהודה", "לו", "לא", "טענו", "א\"ר", "פפא", "בדיילפי"]

def words : List String := paragraph2 ++ paragraph3
abbrev oathOwed (claimedWithAccessory admittedOnlyAccessory : Bool) : Bool := claimedWithAccessory && admittedOnlyAccessory

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 3).take 1 = ["הושעיא"]) else
  if p = «rav-pappa» then decide ((words.drop 31).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 4).take 5 = ["מידי", "כסות", "קתני", "עבד", "קתני"]) ∧
    (oathOwed true true = true ∧ oathOwed false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 13).take 5 = ["שטענו", "עבד", "בכסותו", "ושדה", "בעומריה"]) ∧
    (oathOwed a b = false ↔ (a = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SlaveWithHisGarment
