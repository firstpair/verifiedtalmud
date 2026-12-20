import VerifiedTalmud.Catalog
import VerifiedTalmud.WhatDamageFamiliesShare
/-! 6b:9, 6b:10. Assume damage after the allowed removal period. Ox supplies a liable example without danger at creation, but it moves, unlike the fallen obstacle. Pit gives a stationary example. Among these two accepted analogies each lacks one suggested requirement, so neither movement nor initial dangerousness is common to both. -/
namespace Talmud.TreesWallsAndTwoCounterexamples
open Catalog

def paragraph9 : List String := ["מה", "לשור", "שכן", "דרכו", "לילך", "ולהזיק"]
def paragraph10 : List String := ["בור", "תוכיח", "וחזר", "הדין"]
def context6bp4 : List String := ["רבינא", "אמר", "לאתויי", "הא", "דתנן", "הכותל", "והאילן", "שנפלו", "לרה\"ר", "והזיקו", "פטור", "מלשלם", "נתנו", "לו", "זמן", "לקוץ", "את", "האילן", "ולסתור", "את", "הכותל", "ונפלו", "בתוך", "הזמן", "והזיקו", "פטור", "לאחר", "הזמן", "חייב"]
def context6bp7 : List String := ["לעולם", "דאפקרינהו", "ולא", "דמי", "לבור", "מה", "לבור", "שכן", "תחילת", "עשייתו", "לנזק", "תאמר", "בהני", "שאין", "תחילת", "עשייתן", "לנזק"]
def context6bp8 : List String := ["שור", "יוכיח"]
def words : List String := paragraph9 ++ paragraph10

def dangerousFromStart (x : WhatDamageFamiliesShare.Cause) :=
  decide (x = .pit)
def needsBoth (x : WhatDamageFamiliesShare.Cause) :=
  WhatDamageFamiliesShare.moves x && dangerousFromStart x

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context6bp4.drop 0).take 2 = ["רבינא", "אמר"]) else
  false

theorem ox :
    (inPassage «ravina-(i)» = true ∧
     (context6bp7.drop 13).take 4 = ["שאין", "תחילת", "עשייתן", "לנזק"] ∧
     (context6bp8.drop 0).take 2 = ["שור", "יוכיח"] ∧
     (words.drop 0).take 6 = ["מה", "לשור", "שכן", "דרכו", "לילך", "ולהזיק"]) ∧
    (dangerousFromStart .ox = false ∧ WhatDamageFamiliesShare.moves .ox = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem pit :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 6).take 4 = ["בור", "תוכיח", "וחזר", "הדין"]) ∧
    (WhatDamageFamiliesShare.moves .pit = false ∧ dangerousFromStart .pit = true ∧ needsBoth .pit = false ∧ needsBoth .ox = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreesWallsAndTwoCounterexamples
