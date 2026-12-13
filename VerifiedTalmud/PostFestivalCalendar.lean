import VerifiedTalmud.Catalog

namespace Talmud.PostFestivalCalendar
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 1:1:11.
MODELING: Test Yudan's calendar argument. Number weekdays Sunday zero to Sabbath six. Compute offsets for days ten, twenty-three and twenty-four without assuming a fixed calendar. -/

def proposal (p : Person) (firstDay : Nat) := p=«rabbi-yudan» ∧ (firstDay+22) MOD 7=6

def fastSunday (firstDay : Nat) := (firstDay+9) MOD 7=0

theorem thirteenDayInterval (firstDay : Nat) : proposal «rabbi-yudan» firstDay ↔ fastSunday firstDay := by
  unfold proposal fastSunday
  constructor
  · rintro ⟨_,h⟩
    omega
  · intro h
    exact ⟨rfl,by omega⟩

theorem followingDay (firstDay : Nat) : proposal «rabbi-yudan» firstDay → (firstDay+23) MOD 7=(firstDay+9) MOD 7 := by
  unfold proposal
  rintro ⟨_,h⟩
  omega

end Talmud.PostFestivalCalendar
