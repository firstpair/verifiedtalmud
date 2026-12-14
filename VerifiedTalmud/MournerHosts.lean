import VerifiedTalmud.Catalog

namespace Talmud.MournerHosts
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 3:1:12.
MODELING: Assume a later host was alive when receiving mourners. Order death times in narrative sequence, without estimating years. -/

def first (p : Person) (yassa : Nat) (hiyya : Nat) := p=«rabbi-chiyya-b-abba» ∧ yassa<hiyya

def nextHost (hiyya : Nat) (samuel : Nat) := hiyya<samuel

def lastHost (p : Person) (samuel : Nat) (zeira : Nat) := p=«rav-zera» ∧ samuel<zeira

theorem interveningHosts (yassa : Nat) (hiyya : Nat) (samuel : Nat) (zeira : Nat) : first «rabbi-chiyya-b-abba» yassa hiyya → nextHost hiyya samuel → lastHost «rav-zera» samuel zeira → yassa+3≤zeira := by
  unfold first nextHost lastHost at *
  grind

theorem shortestChronology (yassa : Nat) (hiyya : Nat) (samuel : Nat) (zeira : Nat) : first «rabbi-chiyya-b-abba» yassa hiyya → nextHost hiyya samuel → lastHost «rav-zera» samuel zeira → zeira=yassa+3 → hiyya=yassa+1 ∧ samuel=yassa+2 := by
  unfold first nextHost lastHost at *
  grind

end Talmud.MournerHosts
