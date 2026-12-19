import VerifiedTalmud.Catalog
/-! 31a:17. The baraita requires directing the heart toward Heaven when praying. For a person praying, meeting this one requirement depends on attention. The verse is called an indication, without a claim that attention guarantees an answer. -/
namespace Talmud.AbbaShaulPrayerClue
open Catalog

def words : List String := ["ת\"ר", "המתפלל", "צריך", "שיכוין", "את", "לבו", "לשמים", "אבא", "שאול", "אומר", "סימן", "לדבר", "(תהלים", "י,", "יז)", "תכין", "לבם", "תקשיב", "אזנך"]

def preparation (praying focused : Bool) := !praying || focused

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 7).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 1).take 6 = ["המתפלל", "צריך", "שיכוין", "את", "לבו", "לשמים"]) ∧
    (preparation true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (focused : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 7).take 5 = ["אבא", "שאול", "אומר", "סימן", "לדבר"] ∧
     (words.drop 15).take 4 = ["תכין", "לבם", "תקשיב", "אזנך"]) ∧
    (preparation true focused = focused) := by
  refine ⟨by decide, ?_⟩
  cases focused <;> decide

end Talmud.AbbaShaulPrayerClue
