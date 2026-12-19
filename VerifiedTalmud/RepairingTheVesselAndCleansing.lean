import VerifiedTalmud.Catalog
/-! 95a:1, 95a:2–3, 95a:7. Distinguish the additional restriction on the partly torn cloth from the Torah condition for reentry here. The root-sized hole leaves earthenware useful for solids. Hammering restores the damaged copper vessel. The two paths to qualifying as a vessel differ. Take the seven specified by Rav Naḥman in Rabba bar Avuha’s name. The continuation excludes simultaneous treatment even with all seven present, so mixing everything cannot solve the entry restriction. -/
namespace Talmud.RepairingTheVesselAndCleansing
open Catalog

def paragraph1 : List String := ["מדרבנן", "הוא:"]
def paragraph2 : List String := ["כלי", "חרס", "שיצא", "כו':", "כלי", "אמר", "רחמנא", "ולא", "כלי", "הוא", "שניקב", "בשורש", "קטן:"]
def paragraph3 : List String := ["כלי", "נחשת", "[כו']", "פוחתו", "[וכו']:", "והא", "לאו", "כלי", "הוא", "דרציף", "מרציף", "(הוא)"]
def paragraph7 : List String := ["והא", "בעי", "שבעת", "סממנין", "דא\"ר", "נחמן", "אמר", "רבה", "בר", "אבוה", "דם", "חטאת", "ומראות", "נגעים", "צריכין", "שבעת", "סממנין", "ותניא", "אלא", "שאין", "מכניסין", "מי", "רגלים", "למקדש"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph7
def context94bp16 : List String := ["דמשייר", "ביה", "כדי", "מעפורת", "איני", "והאמר", "רב", "הונא", "ל\"ש", "אלא", "שלא", "שייר", "בה", "כדי", "מעפורת", "אבל", "שייר", "בה", "כדי", "מעפורת", "חבור", "הוי"]
def context95ap7 : List String := ["והא", "בעי", "שבעת", "סממנין", "דא\"ר", "נחמן", "אמר", "רבה", "בר", "אבוה", "דם", "חטאת", "ומראות", "נגעים", "צריכין", "שבעת", "סממנין", "ותניא", "אלא", "שאין", "מכניסין", "מי", "רגלים", "למקדש"]
def context95bp1 : List String := ["וכי", "תימא", "דמבלע", "להו", "בהדי", "שבעה", "סממנין", "ומעבר", "להו", "לכולהו", "כחד", "והתנן", "העבירן", "שלא", "כסדרן", "או", "שהעביר", "שבעתן", "כאחד", "לא", "עשה", "ולא", "כלום"]
def barred (torah additional : Bool) := torah || additional
def vessel (stillHolds repaired : Bool) := stillHolds || repaired
def protocol (number : Nat) (ordered : Bool) := decide (number = 7) && ordered
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context94bp16.drop 5).take 3 = ["והאמר", "רב", "הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context95ap7.drop 4).take 2 = ["דא\"ר", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((context95ap7.drop 6).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  false

theorem cloth  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 2 = ["מדרבנן", "הוא:"]) ∧
    (barred false true ≠ barred false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem twoVessels  :
    ((words.drop 12).take 3 = ["שניקב", "בשורש", "קטן:"] ∧
     (words.drop 24).take 2 = ["דרציף", "מרציף"]) ∧
    (vessel true false = true ∧ vessel false false = false ∧ vessel false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem sequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 41).take 3 = ["צריכין", "שבעת", "סממנין"] ∧
     (words.drop 46).take 5 = ["שאין", "מכניסין", "מי", "רגלים", "למקדש"]) ∧
    (((context95bp1.drop 15).take 8 = ["או", "שהעביר", "שבעתן", "כאחד", "לא", "עשה", "ולא", "כלום"]) ∧ (protocol 7 false ≠ protocol 7 true ∧ protocol 6 true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RepairingTheVesselAndCleansing
