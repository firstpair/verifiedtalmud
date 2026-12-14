import VerifiedTalmud.Catalog
/-! 18a:23–24. Like women and the unlearned, who also do not follow the words, he fulfills it by hearing the reading; the second flag, understanding, does not matter. Ravina objects that even the scholars do not know words like ahashteranim; the duty is the reading and the publicizing of the miracle, which hold for any listener. -/
namespace Talmud.ForeignerHearingTheMegillah
open Catalog

def paragraph23 : List String := ["והלועז", "ששמע", "אשורית", "יצא", "וכו':", "והא", "לא", "ידע", "מאי", "קאמרי", "מידי", "דהוה", "אנשים", "ועמי", "הארץ"]
def paragraph24 : List String := ["מתקיף", "לה", "רבינא", "אטו", "אנן", "האחשתרנים", "בני", "הרמכים", "מי", "ידעינן", "אלא", "מצות", "קריאה", "ופרסומי", "ניסא", "הכא", "נמי", "מצות", "קריאה", "ופרסומי", "ניסא:"]

def words : List String := paragraph23 ++ paragraph24
abbrev fulfills (heardReading understands : Bool) := heardReading
abbrev purpose (reading publicizing : Bool) := reading && publicizing

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 15).take 3 = ["מתקיף", "לה", "רבינא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 5).take 10 = ["והא", "לא", "ידע", "מאי", "קאמרי", "מידי", "דהוה", "אנשים", "ועמי", "הארץ"]) ∧
    (fulfills true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (h : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 25).take 5 = ["אלא", "מצות", "קריאה", "ופרסומי", "ניסא"]) ∧
    (purpose true true = true ∧ fulfills h false = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ForeignerHearingTheMegillah
