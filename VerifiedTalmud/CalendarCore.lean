import VerifiedTalmud.Catalog
/-! 10b:10 parallel to 11a:2. Represent events with single person anchors, distinguishing birth, visitation and release in the record. The two phrasings abbreviate Rosh Hashanah differently. Compare original lists and the common names. -/
namespace Talmud.CalendarCore
open Catalog

def a : List String := ["בפסח", "נולד", "יצחק", "בראש", "השנה", "נפקדה", "שרה", "רחל", "וחנה", "בראש", "השנה", "יצא", "יוסף", "מבית", "האסורין"]
def b : List String := ["בפסח", "נולד", "יצחק", "בר\"ה", "נפקדה", "שרה", "רחל", "וחנה", "בר\"ה", "יצא", "יוסף", "מבית", "האסורין"]

inductive Event | born | remembered | freed deriving DecidableEq
open Event
def core : List (Event × Person) :=
  [(born,«isaac»),(remembered,«sarah»),(remembered,«rachel»),(remembered,«hannah»),(freed,«joseph»)]
theorem identified (p : Person) : (remembered,p) ∈ core ↔ p ∈ [«sarah»,«rachel»,«hannah»] := by
  simp [core]
theorem distinct : (core.map Prod.snd).Nodup ∧ (freed,«joseph») ∈ core ∧ (born,«isaac») ∈ core := by decide
theorem excerpts :
    a.take 3 = b.take 3 ∧ (a.drop 5).take 4 = (b.drop 4).take 4 ∧
    a.drop 11 = b.drop 9 ∧ a.length = b.length + 2 := by decide

end Talmud.CalendarCore
