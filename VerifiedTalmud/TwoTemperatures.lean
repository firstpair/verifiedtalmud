import VerifiedTalmud.Catalog
/-! 111a:1. Rav Pappa’s qualification of Rabbi Yoḥanan. Encode hot as true and cold as false, and consider only the four combinations in the text. -/
namespace Talmud.TwoTemperatures
open Catalog

def mixes (reader authority : Person) (a b : Bool) :=
  reader = «rav-pappa» && authority = «rabbi-yochanan-b-napacha» && a != b


theorem symmetric (a b : Bool) :
    mixes «rav-pappa» «rabbi-yochanan-b-napacha» a b = mixes «rav-pappa» «rabbi-yochanan-b-napacha» b a := by cases a <;> cases b <;> decide

theorem recover (a b c : Bool) :
    (mixes «rav-pappa» «rabbi-yochanan-b-napacha» a b = mixes «rav-pappa» «rabbi-yochanan-b-napacha» a c) ↔ b = c := by cases a <;> cases b <;> cases c <;> decide

end Talmud.TwoTemperatures
