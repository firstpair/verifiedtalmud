import VerifiedTalmud.Catalog
/-! 79b:6–8. The first flag says the Sages issue such decrees in the Temple, the second that fit blood was mixed with unfit blood. The first tanna decrees and pours it out; Rabbi Eliezer does not. Everyone decrees. The first flag says exudate commonly exceeds the blood of the soul, the second that the blood was mixed with exudate. Only if that is common is the mixture poured out. -/
namespace Talmud.DecreeInTheTempleOrCommonExudate
open Catalog

def paragraph6 : List String := ["אמר", "רב", "זביד", "בגוזרין", "גזירה", "במקדש", "קא", "מיפלגי", "דמר", "סבר", "גוזרין", "ומר", "סבר", "לא", "גוזרין"]
def paragraph7 : List String := ["רב", "פפא", "אמר", "דכולי", "עלמא", "גוזרין"]
def paragraph8 : List String := ["והכא", "בדם", "התמצית", "מצוי", "לרבות", "על", "דם", "הנפש", "קא", "מיפלגי", "מר", "סבר", "שכיח", "ומר", "סבר", "לא", "שכיח"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev pourOutDecree (decreeInTemple mixedWithUnfit : Bool) := decreeInTemple && mixedWithUnfit
abbrev pourOutExudate (exudateCommon mixedWithExudate : Bool) := exudateCommon && mixedWithExudate

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 0).take 4 = ["אמר", "רב", "זביד", "בגוזרין"]) else
  if p = «rav-pappa» then decide ((words.drop 15).take 4 = ["רב", "פפא", "אמר", "דכולי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 8).take 7 = ["דמר", "סבר", "גוזרין", "ומר", "סבר", "לא", "גוזרין"]) ∧
    (pourOutDecree d true = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 31).take 7 = ["מר", "סבר", "שכיח", "ומר", "סבר", "לא", "שכיח"]) ∧
    (pourOutExudate c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DecreeInTheTempleOrCommonExudate
