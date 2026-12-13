import VerifiedTalmud.Catalog
/-! 40a:1. Measure lengths in half-finger units. Leave Moses’ absolute length unspecified. -/
namespace Talmud.HalfFingerStandards
open Catalog

def line : List String := ["שעל", "קרן", "מזרחית", "צפונית", "היתה", "יתירה", "על", "של", "משה", "חצי", "אצבע", "ושעל", "קרן", "מזרחית", "דרומית", "היתה", "יתירה", "עליה", "חצי", "אצבע", "נמצאת", "יתירה", "על", "של", "משה", "אצבע"]

def standards (p : Person) (base : Nat) :=
  if p = «moses» then (base+1,base+1+1) else (base,base)
theorem total (n : Nat) : (standards «moses» n).2 = n+2 ∧
    2 * (standards «moses» n).1 = n + (standards «moses» n).2 := by simp [standards]; omega
theorem unique (m a b : Nat) (h : b = m+2) (k : a+a = m+b) : standards «moses» m = (a,b) := by
  simp [standards]; omega
theorem original : line[9]? = line[18]? ∧ line[9]? = some "חצי" ∧
    line.drop 23 = ["של","משה","אצבע"] ∧ (standards «moses» 0).2 = 2 := by decide

end Talmud.HalfFingerStandards
