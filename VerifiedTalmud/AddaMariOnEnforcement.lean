import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16a:11. Count the four occurrences of “said” in the answer. The two interior speakers, Neḥemya and Ḥiyya, carry different patronymics. Stop before the separate question about enforcement. Take thirty and sixty as offsets from a common starting day, with the condition for escalation still in force. This is the schedule in the explanation following the lexical answer. -/
namespace Talmud.AddaMariOnEnforcement
open Catalog

def words : List String := ["ומנלן", "דכפתינן", "ואסרינן", "ועבדינן", "הרדפה", "דכתיב", "(עזרא", "ז,", "כו)", "הן", "למות", "הן", "לשרושי", "הן", "לענש", "נכסין", "ולאסורין", "מאי", "לשרושי", "אמר", "אדא", "מרי", "אמר", "נחמיה", "בר", "ברוך", "אמר", "רב", "חייא", "בר", "אבין", "אמר", "רב", "יהודה", "הרדפה", "מאי", "הרדפה", "אמר", "רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת", "משמיה", "דרב", "מנדין", "לאלתר", "ושונין", "לאחר", "ל'", "ומחרימין", "לאחר", "ששים"]


def speakers : List Person := [«adda-mari-reporter»,«nehemya-bar-baruch»,«rav-hiyya-b-avin»,«rav-yehudah-b-yechezkel»]
def firstPatronymic := (words.drop 24).take 2
def secondPatronymic := (words.drop 29).take 2
def reports := (words.drop 19).take 15
def intervals (start : Nat) := [start,start+30,start+60]

def inPassage (p : Person) : Bool :=
  if p = «adda-mari-reporter» then decide ((words.drop 20).take 2 = ["אדא", "מרי"]) else
  if p = «nehemya-bar-baruch» then decide ((words.drop 23).take 3 = ["נחמיה", "בר", "ברוך"]) else
  if p = «rav-hiyya-b-avin» then decide ((words.drop 27).take 4 = ["רב", "חייא", "בר", "אבין"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 31).take 4 = ["אמר", "רב", "יהודה", "הרדפה"]) else
  false

theorem fourSpeakers :
    (inPassage «adda-mari-reporter» = true ∧
     inPassage «nehemya-bar-baruch» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 17).take 18 = ["מאי", "לשרושי", "אמר", "אדא", "מרי", "אמר", "נחמיה", "בר", "ברוך", "אמר", "רב", "חייא", "בר", "אבין", "אמר", "רב", "יהודה", "הרדפה"]) ∧
    (reports.count "אמר" = speakers.length ∧ speakers.Nodup ∧ firstPatronymic ≠ secondPatronymic ∧ speakers.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem twoEqualIntervals (s : Nat) :
    ((words.drop 47).take 8 = ["מנדין", "לאלתר", "ושונין", "לאחר", "ל'", "ומחרימין", "לאחר", "ששים"]) ∧
    (s + 60 - (s + 30) = s + 30 - s ∧ intervals s = [s,(s + 30),((s + 30)+30)]) := by
  refine ⟨by decide, ?_⟩
  simp [intervals] <;> omega

end Talmud.AddaMariOnEnforcement
