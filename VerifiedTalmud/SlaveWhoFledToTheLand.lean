import VerifiedTalmud.Catalog
/-! 45a:5. The flags mark a slave who fled from abroad to the Land and a master who writes a bill of manumission. Only then is a note for the slave’s value written for him. Rabbi Ami removes the slave altogether on the authority of Rabbi Aḥai bar Yoshiya. The two outcomes never coincide. -/
namespace Talmud.SlaveWhoFledToTheLand
open Catalog

def words : List String := ["ההוא", "עבדא", "דערק", "מחוצה", "לארץ", "לארץ", "אזל", "מריה", "אבתריה", "אתא", "לקמיה", "דרבי", "אמי", "אמר", "ליה", "נכתוב", "לך", "שטרא", "אדמיה", "וכתוב", "ליה", "גיטא", "דחירותא", "ואי", "לא", "מפקנא", "ליה", "מינך", "מדרבי", "אחי", "ברבי", "יאשיה"]

abbrev masterGetsNote (fledToLand freesHim : Bool) := fledToLand && freesHim
abbrev slaveRemoved (fledToLand freesHim : Bool) := fledToLand && !freesHim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 11).take 2 = ["דרבי", "אמי"]) else
  if p = «rabbi-achai-b-yoshiah» then decide ((words.drop 28).take 4 = ["מדרבי", "אחי", "ברבי", "יאשיה"]) else
  false

theorem textualCase (f m : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-achai-b-yoshiah» = true ∧
     (words.drop 15).take 8 = ["נכתוב", "לך", "שטרא", "אדמיה", "וכתוב", "ליה", "גיטא", "דחירותא"]) ∧
    (masterGetsNote f m = true ↔ f = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence (f m : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-achai-b-yoshiah» = true ∧
     (words.drop 23).take 5 = ["ואי", "לא", "מפקנא", "ליה", "מינך"]) ∧
    (slaveRemoved f m = true ↔ f = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.SlaveWhoFledToTheLand
