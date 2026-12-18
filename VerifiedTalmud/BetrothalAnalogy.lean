import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BetrothalAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 8:11:3.
MODELING: Zeira’s report of Hamnuna against assimilating death to divorce. For this argument take permission to remarry as necessary for the proposed entitlement. -/

def ground (p : Person) (free : Prop) (claim : Prop) := p=«rav-zera» ∧ (claim → free)

def analogy (ended : Prop) (claim : Prop) := ended → claim

def attribution3 : List String := ["רִבִּי", "זְעִירָא", "בְשֵׁם", "רַב", "הַמְנוּנָא.", "אֲרוּסָה", "שֶׁמֵּתָה", "אֵין", "לָהּ", "כְּתוּבָּה.", "שֶׁלֹּא", "הוּתְּרָה", "לְהִינָּשֵׂא", "לַשּׁוּק.", "שֶׁלֹּא", "תֹאמַר.", "יֵעָשֶׂה", "כְמִי", "שֶׁגֵּירַשּׁ", "וִיהֵא", "לָהּ", "כְּתוּבָּה.", "לְפוּם", "כֵּן", "צָרִיךְ", "מֵימַר", "אֵין", "לָהּ", "כְּתוּבָּה."]

def participant (p : Person) : Bool :=
  if p = «hamnuna-ketubah-zeira» then decide ((attribution3.drop 3).take 2 = ["רַב", "הַמְנוּנָא."]) else
  false

theorem consequenceOfAnalogy (ended : Prop) (free : Prop) (claim : Prop) : (participant «hamnuna-ketubah-zeira» = true) ∧
    (ground «rav-zera» free claim → analogy ended claim → ended → free) := by
  refine ⟨by decide, ?_⟩
  unfold ground analogy at *
  grind

theorem deathCase (ended : Prop) (free : Prop) (claim : Prop) : (participant «hamnuna-ketubah-zeira» = true) ∧
    (ground «rav-zera» free claim → ended → ¬free → ¬claim ∧ ¬analogy ended claim) := by
  refine ⟨by decide, ?_⟩
  unfold ground analogy at *
  grind

end Talmud.BetrothalAnalogy
