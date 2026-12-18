import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WeddingAbsences
open Catalog

/- SOURCE: Sotah 36b:16–18.
MODELING: Isolate the joint explanation of Muppim and Huppim. It invokes reciprocal absence, unlike the two competing explanations of Ard. -/

def joint (p : Person) (josephSaw : Prop) (benjaminSaw : Prop) := p=«joseph» ∧ ¬josephSaw ∧ ¬benjaminSaw

def attribution16 : List String := ["תניא", "היה", "ראוי", "יוסף", "לצאת", "ממנו", "י\"ב", "שבטים", "כדרך", "שיצאו", "מיעקב", "אביו", "שנאמר", "(בראשית", "לז,", "ב)", "אלה", "תולדות", "יעקב", "יוסף", "אלא", "שיצא", "שכבת", "זרעו", "מבין", "ציפורני", "ידיו", "ואעפ\"כ", "יצאו", "מבנימין", "אחיו", "וכולן", "נקראו", "על", "שמו", "שנאמר", "(בראשית", "מו,", "כא)", "ובני", "בנימין", "בלע", "ובכר", "ואשבל", "וגו'"]
def attribution17 : List String := ["בלע", "שנבלע", "בין", "האומות", "ובכר", "בכור", "לאמו", "היה", "ואשבל", "ששבאו", "אל", "גרא", "שגר", "באכסניות"]
def attribution18 : List String := ["ונעמן", "שנעים", "ביותר", "אחי", "וראש", "אחי", "הוא", "וראשי", "הוא", "מופים", "וחופים", "הוא", "לא", "ראה", "בחופתי", "ואני", "לא", "ראיתי", "בחופתו", "וארד", "שירד", "לבין", "אומות", "העולם", "א\"ד", "וארד", "שפניו", "דומין", "לוורד"]

def participant (p : Person) : Bool :=
  if p = «jacob» then decide ((attribution16.drop 10).take 1 = ["מיעקב"]) else
  if p = «benjamin» then decide ((attribution16.drop 29).take 1 = ["מבנימין"]) else
  if p = «bela» then decide ((attribution17.drop 0).take 1 = ["בלע"]) else
  if p = «becher-son-of-benjamin» then decide ((attribution17.drop 4).take 1 = ["ובכר"]) else
  if p = «ashbel-son-of-benjamin» then decide ((attribution17.drop 8).take 1 = ["ואשבל"]) else
  if p = «gera-son-of-benjamin» then decide ((attribution17.drop 11).take 1 = ["גרא"]) else
  if p = «naaman-son-of-benjamin» then decide ((attribution18.drop 0).take 1 = ["ונעמן"]) else
  if p = «ehi-son-of-benjamin» then decide ((attribution18.drop 3).take 2 = ["אחי", "וראש"]) else
  if p = «rosh-son-of-benjamin» then decide ((attribution18.drop 4).take 1 = ["וראש"]) else
  if p = «muppim-son-of-benjamin» then decide ((attribution18.drop 9).take 1 = ["מופים"]) else
  if p = «huppim-son-of-benjamin» then decide ((attribution18.drop 10).take 1 = ["וחופים"]) else
  if p = «ard» then decide ((attribution18.drop 19).take 2 = ["וארד", "שירד"]) else
  false

def sons : List Person := [«bela», «becher-son-of-benjamin», «ashbel-son-of-benjamin», «gera-son-of-benjamin», «naaman-son-of-benjamin», «ehi-son-of-benjamin», «rosh-son-of-benjamin», «muppim-son-of-benjamin», «huppim-son-of-benjamin», «ard»]

theorem reciprocity (josephSaw : Prop) (benjaminSaw : Prop) : (participant «jacob» = true ∧
     participant «benjamin» = true ∧
     participant «bela» = true ∧
     participant «becher-son-of-benjamin» = true ∧
     participant «ashbel-son-of-benjamin» = true ∧
     participant «gera-son-of-benjamin» = true ∧
     participant «naaman-son-of-benjamin» = true ∧
     participant «ehi-son-of-benjamin» = true ∧
     participant «rosh-son-of-benjamin» = true ∧
     participant «muppim-son-of-benjamin» = true ∧
     participant «huppim-son-of-benjamin» = true ∧
     participant «ard» = true ∧
     sons.Nodup ∧ sons.length = 10 ∧ sons[7]? = some «muppim-son-of-benjamin» ∧ sons[8]? = some «huppim-son-of-benjamin») ∧
    (¬josephSaw → (joint «joseph» josephSaw benjaminSaw ↔ ¬benjaminSaw)) := by
  refine ⟨by unfold sons; decide, ?_⟩
  unfold joint at *
  grind

theorem lossOfDirection (josephSaw : Prop) (benjaminSaw : Prop) : (participant «jacob» = true ∧
     participant «benjamin» = true ∧
     participant «bela» = true ∧
     participant «becher-son-of-benjamin» = true ∧
     participant «ashbel-son-of-benjamin» = true ∧
     participant «gera-son-of-benjamin» = true ∧
     participant «naaman-son-of-benjamin» = true ∧
     participant «ehi-son-of-benjamin» = true ∧
     participant «rosh-son-of-benjamin» = true ∧
     participant «muppim-son-of-benjamin» = true ∧
     participant «huppim-son-of-benjamin» = true ∧
     participant «ard» = true ∧
     sons.Nodup ∧ sons.length = 10 ∧ sons[7]? = some «muppim-son-of-benjamin» ∧ sons[8]? = some «huppim-son-of-benjamin») ∧
    (joint «joseph» josephSaw benjaminSaw ↔ joint «joseph» benjaminSaw josephSaw) := by
  refine ⟨by unfold sons; decide, ?_⟩
  unfold joint at *
  grind

end Talmud.WeddingAbsences
