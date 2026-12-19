import VerifiedTalmud.Catalog
import VerifiedTalmud.DelayAndGatheringBones
/-! 92a:1, 92a:17. For this comparison take a positive collection as defined in Jerusalem Sanhedrin and set aside other sources of impurity. In the Bavli’s mishnah immersion and nightfall suffice for sacred food in this case. Compare two separate requests concerning a field with possible scattered remains. The agreement allows inspection for those bringing the Paschal offering and does not extend this procedure to teruma. -/
namespace Talmud.BoneGatheringAndCheckingAField
open Catalog

def paragraph1 : List String := ["והמלקט", "לו", "עצמות", "טובל", "ואוכל", "בקדשים"]
def paragraph17 : List String := ["בית", "הפרס", "דתנן", "ושוין", "ב\"ש", "וב\"ה"]

def words : List String := paragraph1 ++ paragraph17
def context91bp17 : List String := ["מתני׳", "אונן", "טובל", "ואוכל", "את", "פסחו", "לערב", "אבל", "לא", "בקדשים", "השומע", "על", "מתו"]
def context92bp1 : List String := ["שבודקין", "לעושי", "פסח", "ואין", "בודקין", "לאוכלי", "תרומה"]
def collector (n : Nat) (immersed evening : Bool) :=
  DelayAndGatheringBones.gathering true n && immersed && evening
def inspectFor (pesach teruma : Bool) := pesach && !teruma

theorem afterImmersion (n : Nat) (immersed evening : Bool) :
    ((words.drop 0).take 6 = ["והמלקט", "לו", "עצמות", "טובל", "ואוכל", "בקדשים"]) ∧
    (((context91bp17.drop 10).take 3 = ["השומע", "על", "מתו"]) ∧ (collector (n+1) immersed evening = (immersed && evening))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [collector, DelayAndGatheringBones.gathering]

theorem field  :
    ((words.drop 6).take 6 = ["בית", "הפרס", "דתנן", "ושוין", "ב\"ש", "וב\"ה"]) ∧
    (((context92bp1.drop 0).take 7 = ["שבודקין", "לעושי", "פסח", "ואין", "בודקין", "לאוכלי", "תרומה"]) ∧ (inspectFor true false = true ∧ inspectFor false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoneGatheringAndCheckingAField
