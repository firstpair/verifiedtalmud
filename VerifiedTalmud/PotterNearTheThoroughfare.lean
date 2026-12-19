import VerifiedTalmud.Catalog
/-! 24b:4–6. On Rabbi Ḥama bar Ukva’s resolution, without the tools that invite buyers, pots away from the roadside have neither of the modeled exposures. With the roadside risk confined to the outer row and buyers assumed to handle both, this mixed outcome identifies the no-tools roadside case. -/
namespace Talmud.PotterNearTheThoroughfare
open Catalog

def paragraph4 : List String := ["והתניא", "אלו", "ואלו", "טהורות", "א\"ר", "חמא", "בר", "עוקבא", "בשאין", "כלי", "אומנותו", "בידו"]
def paragraph5 : List String := ["ואלא", "הא", "דתנן", "הפנימיות", "טהורות", "והחיצונות", "טמאות", "היכי", "משכחת", "לה"]
def paragraph6 : List String := ["דסמיכא", "לרשות", "הרבים", "ומשום", "חיפופי", "רשות", "הרבים"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
def exposed (tools roadside outer : Bool) := tools || (roadside && outer)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hamai-b-uqba» then decide ((words.drop 5).take 3 = ["חמא", "בר", "עוקבא"]) else
  false

theorem textualCase (outer : Bool) :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     (words.drop 1).take 3 = ["אלו", "ואלו", "טהורות"] ∧
     (words.drop 8).take 4 = ["בשאין", "כלי", "אומנותו", "בידו"]) ∧
    (exposed false false outer = false) := by
  refine ⟨by decide, ?_⟩
  cases outer <;> decide

theorem consequence (tools road : Bool) :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     (words.drop 15).take 4 = ["הפנימיות", "טהורות", "והחיצונות", "טמאות"] ∧
     (words.drop 22).take 7 = ["דסמיכא", "לרשות", "הרבים", "ומשום", "חיפופי", "רשות", "הרבים"]) ∧
    ((exposed tools road false = false ∧ exposed tools road true = true) ↔ tools = false ∧ road = true) := by
  refine ⟨by decide, ?_⟩
  cases tools <;> cases road <;> decide

end Talmud.PotterNearTheThoroughfare
