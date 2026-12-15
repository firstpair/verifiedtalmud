import VerifiedTalmud.Catalog
/-! 60a:19–20. Read the four speeches in order, distinguishing intended movement from completed movement. Count the continuation after departure as part of the same speech. -/
namespace Talmud.FourMomentsOfTheCityPrayer
open Catalog

def paragraph19 : List String := ["הנכנס", "לכרך:"]
def paragraph20 : List String := ["תנו", "רבנן", "בכניסתו", "מהו", "אומר", "יהי", "רצון", "מלפניך", "ה'", "אלהי", "שתכניסני", "לכרך", "זה", "לשלום", "נכנס", "אומר", "מודה", "אני", "לפניך", "ה'", "אלהי", "שהכנסתני", "לכרך", "זה", "לשלום", "בקש", "לצאת", "אומר", "יהי", "רצון", "מלפניך", "ה'", "אלהי", "ואלהי", "אבותי", "שתוציאני", "מכרך", "זה", "לשלום", "יצא", "אומר", "מודה", "אני", "לפניך", "ה'", "אלהי", "שהוצאתני", "מכרך", "זה", "לשלום", "וכשם", "שהוצאתני", "לשלום", "כך", "תוליכני", "לשלום", "ותסמכני", "לשלום", "ותצעידני", "לשלום", "ותצילני", "מכף", "כל", "אויב", "ואורב", "בדרך"]

def words : List String := paragraph19 ++ paragraph20
inductive Stage where | approach | entered | leaving | departed deriving DecidableEq
abbrev order := [Stage.approach,.entered,.leaving,.departed]
abbrev thanks (s : Stage) := s == .entered || s == .departed
abbrev petition (s : Stage) := s != .entered

theorem textualCase  :
    ((words.drop 12).take 4 = ["שתכניסני", "לכרך", "זה", "לשלום"] ∧
     (words.drop 23).take 4 = ["שהכנסתני", "לכרך", "זה", "לשלום"] ∧
     (words.drop 37).take 4 = ["שתוציאני", "מכרך", "זה", "לשלום"] ∧
     (words.drop 48).take 4 = ["שהוצאתני", "מכרך", "זה", "לשלום"]) ∧
    (order.filter thanks = [.entered,.departed] ∧ order.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Stage) :
    ((words.drop 41).take 4 = ["יצא", "אומר", "מודה", "אני"] ∧
     (words.drop 55).take 3 = ["כך", "תוליכני", "לשלום"]) ∧
    ((thanks s = true ∧ petition s = true) ↔ s = .departed) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FourMomentsOfTheCityPrayer
