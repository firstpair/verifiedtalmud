import VerifiedTalmud.Catalog
/-! 57a:1. The opening phrase qualifies the event at the end of 56b as a deception. The son was unharmed. The account reports collapse and relaxation before the return of the intestines and closure of the wound. -/
namespace Talmud.IllusionAndRecovery
open Catalog

def words : List String := ["באחוזת", "עינים", "אינגיד", "ואיתנח", "עול", "למעייניה", "וחייטיה", "לכרסיה:"]

abbrev modifier582 := words.take 2
abbrev events582 := words.drop 2

theorem textualCase  :
    ((words.drop 0).take 2 = ["באחוזת", "עינים"]) ∧
    (modifier582 = ["באחוזת", "עינים"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 6 = ["אינגיד", "ואיתנח", "עול", "למעייניה", "וחייטיה", "לכרסיה:"]) ∧
    (events582.take 2 = ["אינגיד", "ואיתנח"] ∧ events582.drop 2 = ["עול", "למעייניה", "וחייטיה", "לכרסיה:"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IllusionAndRecovery
