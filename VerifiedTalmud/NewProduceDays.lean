import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NewProduceDays
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 11:4:3.
MODELING: Compare Aha’s thirty days with the local period of mashing. Take endpoints inclusively on a one-based calendar. -/

def fixed (day : Nat) := day≤30

def ordinary (day : Nat) (custom : Nat) := day≤custom

def attribution3 : List String := ["וְאֵלּוּ", "הֵן", "הַחֲדָשׁוֹת", "כָּל", "זְמָן", "שֶׁהַבִּרְיוֹת", "רְגִילִים", "לַחֲבוֹט.", "רִבִּי", "אָחָא", "אָמַר", "עַד", "שְׁלֹשִׁים", "יוֹם."]

def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((attribution3.drop 8).take 2 = ["רִבִּי", "אָחָא"]) else
  false

theorem shortCustom (day : Nat) (custom : Nat) : (participant «rav-aha» = true) ∧
    (fixed day → ¬ordinary day custom → custom<30) := by
  refine ⟨by decide, ?_⟩
  unfold fixed ordinary at *
  grind

theorem everyDate (custom : Nat) : (participant «rav-aha» = true) ∧
    ((∀ d, fixed d ↔ ordinary d custom) ↔ custom=30) := by
  refine ⟨by decide, ?_⟩
  unfold fixed ordinary
  constructor
  · intro h; have a := h 30; have b := h custom; grind
  · grind

end Talmud.NewProduceDays
