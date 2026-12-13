import VerifiedTalmud.Catalog

namespace Talmud.TimeBlessing
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 10:5:4.
MODELING: Restrict the two teachings to calendar days. The first makes pilgrimage necessary, the second makes a holy convocation sufficient. -/

def onlyThree (pilgrimage : Prop) (bless : Prop) := bless → pilgrimage

def holyDay (holy : Prop) (bless : Prop) := holy → bless

theorem conflictingCase (pilgrimage : Prop) (holy : Prop) (bless : Prop) : onlyThree pilgrimage bless → holyDay holy bless → (holy → pilgrimage) := by
  unfold onlyThree holyDay at *
  grind

theorem exactSplit (pilgrimage : Prop) (holy : Prop) (bless : Prop) : holy → ¬pilgrimage → (onlyThree pilgrimage bless ↔ ¬holyDay holy bless) := by
  unfold onlyThree holyDay at *
  grind

end Talmud.TimeBlessing
