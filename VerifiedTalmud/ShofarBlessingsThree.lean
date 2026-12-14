import VerifiedTalmud.Catalog
/-! 34b:6–7. A true flag denotes the blasts and blessings of Rosh HaShana and Yom Kippur, which the teaching sets apart. A false flag denotes the others. The themes are kingship, remembrance and shofar. -/
namespace Talmud.ShofarBlessingsThree
open Catalog

def paragraph6 : List String := ["ת\"ר", "תקיעות", "אין", "מעכבות", "זו", "את", "זו", "ברכות", "אין", "מעכבות", "זו", "את", "זו", "תקיעות", "וברכות", "של", "ר\"ה", "ושל", "יוה\"כ", "מעכבות"]
def paragraph7 : List String := ["מ\"ט", "אמר", "רבה", "אמר", "הקב\"ה", "אמרו", "לפני", "בר\"ה", "מלכיות", "זכרונות", "ושופרות", "מלכיות", "כדי", "שתמליכוני", "עליכם", "זכרונות", "כדי", "שיבא", "לפני", "זכרוניכם", "לטובה", "ובמה", "בשופר:"]

def words : List String := paragraph6 ++ paragraph7
abbrev hinder (festivalSet : Bool) := festivalSet

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 21).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 1).take 12 = ["תקיעות", "אין", "מעכבות", "זו", "את", "זו", "ברכות", "אין", "מעכבות", "זו", "את", "זו"]) ∧
    (hinder f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (k z s : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 28).take 3 = ["מלכיות", "זכרונות", "ושופרות"]) ∧
    (k = 1 → z = 1 → s = 1 → k + z + s = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShofarBlessingsThree
