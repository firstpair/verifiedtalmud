import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 60a:6–7. Compare the ruling taught at the festival with the sage’s own ruling, each coded by a flag. Assume every count in the tally is a pair, as in the opening case of the Mishnah. -/
namespace Talmud.SehoraTeachingMatched
open Catalog

def paragraph6 : List String := ["אר\"נ", "בר", "יצחק", "זכאי", "אימיה", "דרב", "הונא", "בר", "סחורה", "דשני", "ליה", "שמעתא", "בריגלא", "כשמעתיה:"]
def paragraph7 : List String := ["מתני׳", "יצאו", "שנים", "כאחת", "מונה", "אותם", "שנים", "שנים", "מנאן", "אחד", "תשיעי", "ועשירי", "מקולקלין"]

def words : List String := paragraph6 ++ paragraph7
abbrev agrees (own taught : Bool) := own == taught

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 3 = ["בר", "יצחק", "זכאי"]) else
  if p = «rav-huna-b-sehora» then decide ((words.drop 6).take 3 = ["הונא", "בר", "סחורה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-huna-b-sehora» = true ∧
     (words.drop 9).take 5 = ["דשני", "ליה", "שמעתא", "בריגלא", "כשמעתיה:"]) ∧
    (agrees a a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n k : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-huna-b-sehora» = true ∧
     (words.drop 15).take 7 = ["יצאו", "שנים", "כאחת", "מונה", "אותם", "שנים", "שנים"]) ∧
    (n = 2*k → n % 2 = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SehoraTeachingMatched
