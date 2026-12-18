import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 66b:15–17. RECONCILIATION In the reply, three kinship expressions refer to relatives through a female link. Encode the paths from the Levite. -/
namespace Talmud.LeviticalKin
open Catalog

inductive Link where | father | mother | son | daughter deriving DecidableEq
inductive Kin where | elder | brother | young deriving DecidableEq
def route (speaker : Person) (k : Kin) :=
  if speaker = «rav-yehudah-b-yechezkel» then
    match k with
    | .elder => [Link.mother, .father]
    | .brother => [.mother,.son]
    | .young => [.daughter,.son]
  else []

def attribution15 : List String := ["אמר", "רב", "יהודה", "שבטו", "של", "לוי", "לא", "עבד", "עבודת", "כוכבים", "שנאמר", "(שמות", "לב,", "כו)", "ויעמוד", "משה", "בשער", "המחנה", "וגו'"]
def attribution16 : List String := ["יתיב", "רבינא", "וקאמר", "להא", "שמעתא", "איתיביה", "בני", "ר'", "פפא", "בר", "אבא", "לרבינא", "(דברים", "לג,", "ט)", "האומר", "לאביו", "ולאמו", "לא", "ראיתיו"]

def participant (p : Person) : Bool :=
  if p = «moses» then decide ((attribution15.drop 15).take 1 = ["משה"]) else
  if p = «ravina-unspecified» then decide ((attribution16.drop 1).take 1 = ["רבינא"]) else
  if p = «pappa-b-abba» then decide ((attribution16.drop 6).take 5 = ["בני", "ר'", "פפא", "בר", "אבא"]) else
  false

theorem first (k : Kin) : (participant «moses» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «pappa-b-abba» = true) ∧
    ((route «rav-yehudah-b-yechezkel» k).head? = some .mother ↔ k ≠ .young) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem distinct (x y : Kin) : (participant «moses» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «pappa-b-abba» = true) ∧
    (route «rav-yehudah-b-yechezkel» x = route «rav-yehudah-b-yechezkel» y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem female (k : Kin) :
    (participant «moses» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «pappa-b-abba» = true) ∧
    (Link.mother ∈ route «rav-yehudah-b-yechezkel» k ∨ Link.daughter ∈ route «rav-yehudah-b-yechezkel» k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.LeviticalKin
