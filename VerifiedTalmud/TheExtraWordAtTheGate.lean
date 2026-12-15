import VerifiedTalmud.Catalog
/-! 90b:1. Compare the occurrence of the location term with its absence in the suggested shorter wording. The curse reported in the objection can explain death. The extra price allusion requires reading the gate term in the second sense. -/
namespace Talmud.TheExtraWordAtTheGate
open Catalog

def words : List String := ["וכתיב", "(מלכים", "ב", "ז,", "כ)", "ויהי", "לו", "כן", "וירמסו", "אותו", "העם", "בשער", "וימות", "ודילמא", "קללת", "אלישע", "גרמה", "ליה", "דאמר", "רב", "יהודה", "אמר", "רב", "קללת", "חכם", "אפי'", "על", "חנם", "היא", "באה", "אם", "כן", "לכתוב", "קרא", "וירמסוהו", "וימות", "מאי", "בשער", "על", "עסקי", "שער"]

abbrev verse := (words.drop 5).take 8
abbrev priceHint (gateMention priceReading : Bool) := gateMention && priceReading

def inPassage (p : Person) : Bool :=
  if p = «elisha» then decide ((words.drop 15).take 1 = ["אלישע"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 19).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 22).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «elisha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 5 = ["וירמסו", "אותו", "העם", "בשער", "וימות"] ∧
     (words.drop 30).take 6 = ["אם", "כן", "לכתוב", "קרא", "וירמסוהו", "וימות"]) ∧
    ("בשער" ∈ verse ∧ "בשער" ∉ (["וירמסוהו","וימות"] : List String)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «elisha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 36).take 5 = ["מאי", "בשער", "על", "עסקי", "שער"]) ∧
    (priceHint true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheExtraWordAtTheGate
