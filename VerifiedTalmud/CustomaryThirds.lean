import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CustomaryThirds
open Catalog

/- SOURCE: Bava Metzia 110a:10–12.
MODELING: Use Abaye’s account of the actual disagreement. The crop contains six equal units per block. The owner claims a third and the worker a half. Only the two customs discussed are compared. -/

def share (p : Person) (half : Bool) (blocks : Nat) :=
  if p=«rav-nachman-b-yaakov» ∧ half then 3*blocks else 2*blocks

def attribution12 : List String := ["אמר", "להו", "רב", "מרי", "ברה", "דבת", "שמואל", "הכי", "אמר", "אביי", "אפילו", "באתרא", "דשקיל", "אריסא", "פלגא", "פליגי", "רב", "יהודה", "אמר", "בעל", "הבית", "נאמן", "דאי", "בעי", "אמר", "שכירי", "ולקיטי", "הוא:"]

def participant (p : Person) : Bool :=
  if p = «rav-mari-son-of-shmuels-daughter» then decide ((attribution12.drop 2).take 5 = ["רב", "מרי", "ברה", "דבת", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((attribution12.drop 5).take 2 = ["דבת", "שמואל"]) else
  if p = «abaye» then decide ((attribution12.drop 8).take 2 = ["אמר", "אביי"]) else
  false

theorem difference (n : Nat) :
    (participant «rav-mari-son-of-shmuels-daughter» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «abaye» = true) ∧
    (share «rav-nachman-b-yaakov» true n - share «rav-yehudah-b-yechezkel» true n = n) := by
  refine ⟨by decide, ?_⟩
  have ne : «rav-yehudah-b-yechezkel» ≠ «rav-nachman-b-yaakov» := by decide
  simp [share,ne]
  omega

theorem agreement (n : Nat) (b : Bool) :
    (participant «rav-mari-son-of-shmuels-daughter» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «abaye» = true) ∧
    ((share «rav-nachman-b-yaakov» b n = share «rav-yehudah-b-yechezkel» b n) ↔
    n=0 ∨ b=false) := by
  refine ⟨by decide, ?_⟩
  have ne : «rav-yehudah-b-yechezkel» ≠ «rav-nachman-b-yaakov» := by decide
  cases b <;> simp [share,ne] <;> omega

theorem equalDivision (n : Nat) (b : Bool) (h : 0<n) :
    (participant «rav-mari-son-of-shmuels-daughter» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «abaye» = true) ∧
    ((share «rav-nachman-b-yaakov» b n = 6*n-share «rav-nachman-b-yaakov» b n) ↔ b=true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> simp [share] <;> omega

end Talmud.CustomaryThirds
