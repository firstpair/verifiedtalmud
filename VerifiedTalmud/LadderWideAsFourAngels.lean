import VerifiedTalmud.Catalog
/-! 91b:9–10. Two angels were ascending and two descending (“ascending and descending” read as two each), so four met on the ladder at once. Each angel’s body was like Tarshish, which by tradition is two thousand parasangs; four angels side by side make eight thousand, the width the baraita gives. -/
namespace Talmud.LadderWideAsFourAngels
open Catalog

def paragraph9 : List String := ["(בראשית", "כח,", "יב)", "ויחלום", "והנה", "סולם", "מוצב", "ארצה", "תנא", "כמה", "רחבו", "של", "סולם", "שמונת", "אלפים", "פרסאות", "דכתיב", "(בראשית", "כח,", "יב)", "והנה", "מלאכי", "אלהים", "עולים", "ויורדים", "בו", "עולים", "שנים", "ויורדים", "שנים", "וכי", "פגעו", "בהדי", "הדדי", "הוו", "להו", "ארבעה"]
def paragraph10 : List String := ["וכתיב", "ביה", "במלאך", "(דניאל", "י,", "ו)", "וגויתו", "כתרשיש", "וגמירי", "דתרשיש", "תרי", "אלפי", "פרסי", "הוו"]

def words : List String := paragraph9 ++ paragraph10
abbrev angelsMeeting (up down : Nat) : Nat := up + down
abbrev ladderWidth (angels angelWidth : Nat) : Nat := angels * angelWidth

theorem textualCase  :
    ((words.drop 26).take 4 = ["עולים", "שנים", "ויורדים", "שנים"]) ∧
    (angelsMeeting 2 2 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 47).take 4 = ["תרי", "אלפי", "פרסי", "הוו"]) ∧
    (ladderWidth (angelsMeeting 2 2) 2000 = 8000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LadderWideAsFourAngels
