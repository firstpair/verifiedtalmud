import VerifiedTalmud.Catalog
/-! 30a:15–17. The baraita follows Rabbi Akiva, who requires the seven clean days to be counted in our presence. The flags mark Rabbi Akiva’s view and counting in our presence. The baraita holds that immersion at its proper time is a mitzva, so she immerses every day; Rabbi Yosei son of Rabbi Yehuda says one immersion at the end suffices. The flag marks his view; the number is the days. -/
namespace Talmud.CountedInOurPresenceAndOneImmersion
open Catalog

def paragraph15 : List String := ["ש\"מ", "תלת", "ש\"מ", "ר\"ע", "היא", "דאמר", "בעינן", "ספורים", "בפנינו"]
def paragraph16 : List String := ["וש\"מ", "ר\"ש", "היא", "דאמר", "אבל", "אמרו", "חכמים", "אסור", "לעשות", "כן", "שמא", "תבא", "לידי", "ספק"]
def paragraph17 : List String := ["וש\"מ", "טבילה", "בזמנה", "מצוה", "ורבי", "יוסי", "בר'", "יהודה", "אומר", "דיה", "לטבילה", "באחרונה", "ולא", "אמרינן", "טבילה", "בזמנה", "מצוה"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev countsValid (akiva inOurPresence : Bool) : Bool := !akiva || inOurPresence
abbrev immersionsNeeded (oneAtEnd : Bool) (days : Nat) : Nat := if oneAtEnd then 1 else days

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 1 = ["ר\"ע"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 27).take 2 = ["ורבי", "יוסי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 6).take 3 = ["בעינן", "ספורים", "בפנינו"]) ∧
    (countsValid true false = false ∧ countsValid true true = true ∧ countsValid false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 32).take 3 = ["דיה", "לטבילה", "באחרונה"]) ∧
    (immersionsNeeded true 7 = 1 ∧ immersionsNeeded false 7 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountedInOurPresenceAndOneImmersion
