import VerifiedTalmud.Catalog
/-! 30b:9. They said no song at all. The first flag is the Babylonian interpretation; the second that a weekday song was said. They said the weekday song with the afternoon daily offering. The first flag is the Babylonian interpretation; the second that a weekday song was said. -/
namespace Talmud.WhatErrorTheLevitesMade
open Catalog

def words : List String := ["גמ׳", "מה", "קלקול", "קלקלו", "הלוים", "בשיר", "הכא", "תרגימו", "שלא", "אמרו", "שירה", "כל", "עיקר", "רבי", "זירא", "אמר", "שאמרו", "שירה", "של", "חול", "עם", "תמיד", "של", "בין", "הערבים"]

abbrev songSaid (babylonView : Bool) (weekdaySong : Bool) : Bool := !babylonView || weekdaySong

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 13).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 8).take 5 = ["שלא", "אמרו", "שירה", "כל", "עיקר"]) ∧
    (songSaid true false = false ∧ songSaid b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 16).take 9 = ["שאמרו", "שירה", "של", "חול", "עם", "תמיד", "של", "בין", "הערבים"]) ∧
    (songSaid false w = true ∧ songSaid true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WhatErrorTheLevitesMade
