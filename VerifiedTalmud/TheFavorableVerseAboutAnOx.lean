import VerifiedTalmud.Catalog
import VerifiedTalmud.RidingTheOxInADream
/-! 56b:15. Use discrete positions with the adverse verse after position zero. When praise would otherwise come at or after that verse it needs more than the gap, since a tie does not count as precedence. This orders the recitations alone. Hold the order of verses fixed. Reuse the distinct narrative alternatives in the following baraita. Both directions of riding remain compatible with that same order and have different reported interpretations. No efficacy of dream interpretation is assumed. -/
namespace Talmud.TheFavorableVerseAboutAnOx
open Catalog

def words : List String := ["הרואה", "שור", "בחלום", "ישכים", "ויאמר", "(דברים", "לג,", "יז)", "בכור", "שורו", "הדר", "לו", "קודם", "שיקדמנו", "פסוק", "אחר", "(שמות", "כא,", "כח)", "כי", "יגח", "שור", "את", "איש"]
def context56bp16 : List String := ["תנו", "רבנן", "חמשה", "דברים", "נאמרו", "בשור", "האוכל", "מבשרו", "מתעשר", "נגחו", "הויין", "ליה", "בנים", "שמנגחים", "בתורה", "נשכו", "יסורין", "באים", "עליו", "בעטו", "דרך", "רחוקה", "נזדמנה", "לו", "רכבו", "עולה", "לגדולה"]
def context56bp17 : List String := ["והתניא", "רכבו", "מת", "לא", "קשיא", "הא", "דרכיב", "הוא", "לתורא", "הא", "דרכיב", "תורא", "לדידיה"]


def preferred (praise harm : Nat) := praise < harm
def moveEarlier (delay now : Nat) := now - delay

theorem priority (now harm delay : Nat) :
    ((words.drop 3).take 2 = ["ישכים", "ויאמר"] ∧
     (words.drop 8).take 4 = ["בכור", "שורו", "הדר", "לו"] ∧
     (words.drop 12).take 4 = ["קודם", "שיקדמנו", "פסוק", "אחר"]) ∧
    (0 < harm → harm ≤ now → (preferred (moveEarlier delay now) harm ↔ now - harm < delay)) := by
  refine ⟨by decide, ?_⟩
  unfold preferred moveEarlier
  omega

theorem dreamDetail (a b : Nat) (rider : Bool) :
    ((context56bp16.drop 24).take 3 = ["רכבו", "עולה", "לגדולה"] ∧
     (context56bp17.drop 5).take 8 = ["הא", "דרכיב", "הוא", "לתורא", "הא", "דרכיב", "תורא", "לדידיה"] ∧
     (words.drop 19).take 5 = ["כי", "יגח", "שור", "את", "איש"]) ∧
    (preferred a b → preferred a b ∧ RidingTheOxInADream.ridingOmen rider (!rider) ≠ RidingTheOxInADream.ridingOmen (!rider) rider) := by
  refine ⟨by decide, ?_⟩
  intro h
  refine ⟨h, ?_⟩
  cases rider <;> decide

end Talmud.TheFavorableVerseAboutAnOx
