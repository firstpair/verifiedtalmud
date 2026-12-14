import VerifiedTalmud.Catalog
/-! 10a:16. The first flag marks the ruling of Rabba, the second his retraction; Rav Naḥman’s ruling is unfit whatever Rabba later does. Rabba first said fit, then retracted to Rav Naḥman’s view because of Rav Ashi’s inference; once retracted (second flag) the offering is unfit on either view. -/
namespace Talmud.RabbaConcedesToRavNahman
open Catalog

def words : List String := ["איתמר", "שחטה", "לשמה", "לזרוק", "דמה", "שלא", "לשמה", "רב", "נחמן", "אמר", "פסולה", "רבה", "אמר", "כשרה", "והדר", "ביה", "רבה", "לגבי", "רב", "נחמן", "מק\"ו", "דרב", "אשי:"]

abbrev offeringFit (followsRabba retracted : Bool) := followsRabba && !retracted

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 7).take 3 = ["רב", "נחמן", "אמר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 11).take 2 = ["רבה", "אמר"]) else
  if p = «rav-ashi» then decide ((words.drop 21).take 2 = ["דרב", "אשי:"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 7).take 4 = ["רב", "נחמן", "אמר", "פסולה"]) ∧
    (offeringFit false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 14).take 6 = ["והדר", "ביה", "רבה", "לגבי", "רב", "נחמן"]) ∧
    (offeringFit f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RabbaConcedesToRavNahman
