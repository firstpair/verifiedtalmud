import VerifiedTalmud.Catalog
/-! 25a:13–14. The north wind, which cheapens gold because it reduces rain and grain. The south wind brings showers and makes the grass grow. The first flag marks the south wind, the second the north. -/
namespace Talmud.FourWindsInTheSongOfMoses
open Catalog

def paragraph13 : List String := ["תזל", "כטל", "אמרתי", "זו", "רוח", "צפונית", "שמזלת", "את", "הזהב", "וכן", "הוא", "אומר", "(ישעיהו", "מו,", "ו)", "הזלים", "זהב", "מכיס"]
def paragraph14 : List String := ["כשעירים", "עלי", "דשא", "זו", "רוח", "מזרחית", "שמסערת", "את", "כל", "העולם", "כשעיר", "וכרביבים", "עלי", "עשב", "זו", "רוח", "דרומית", "שהיא", "מעלה", "רביבים", "ומגדלת", "עשבים"]

def words : List String := paragraph13 ++ paragraph14
abbrev devaluesGold (north : Bool) : Bool := north
abbrev growth (south north : Bool) : Bool := south && !north

theorem textualCase  :
    ((words.drop 3).take 6 = ["זו", "רוח", "צפונית", "שמזלת", "את", "הזהב"]) ∧
    (devaluesGold true = true ∧ devaluesGold false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 32).take 6 = ["זו", "רוח", "דרומית", "שהיא", "מעלה", "רביבים"]) ∧
    (growth true false = true ∧ growth s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FourWindsInTheSongOfMoses
