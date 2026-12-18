import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SubsequentRitesAnalogy
open Catalog
set_option autoImplicit false

def extendsAll (p : Person) (a b c x : Prop) := p=«rabbi-yaakov-b-zavdi» ∧ (x → a ∧ b ∧ c)

def attribution6 : List String := ["רִבִּי", "יִרְמְיָה", "בָּעֵי", "וְאַף", "לְעִנְיָין", "שְׁאָר", "הַדְּבָרִים", "כֵּן", "מְקַבֵּל", "וְאַחַר", "כָּךְ", "זוֹרֵק", "קוֹמֵץ", "וְאַחַר", "כָּךְ", "מַקְטִיר", "שׂוֹרֵף", "וְאַחַר", "כָּךְ", "מַזֶּה.", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "בְשֵׁם", "רִבִּי", "יִצְחָק", "מִן", "מַה", "דְּתַנֵּי", "עָשׂוּ", "אוֹתָהּ", "כְּחַטָּאת", "גְּזוּלָה", "שֶׁלֹּא", "נוֹדְעָה", "לְרַבִּים", "שֶׁהִיא", "מְכַפֶּרֶת.", "הָדָה", "אָמְרָה", "שֶׁהוּא", "מְקַבֵּל", "וְאַחַר", "כָּךְ", "זוֹרֵק", "קוֹמֵץ", "וְאַחַר", "כָּךְ", "מַקְטִיר", "שׂוֹרֵף", "וְאַחַר", "כָּךְ", "מַזֶּה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((attribution6.drop 0).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-yitzhak» then decide ((attribution6.drop 24).take 3 = ["בְשֵׁם", "רִבִּי", "יִצְחָק"]) else
  false

theorem denial (a b c x : Prop) (h : extendsAll «rabbi-yaakov-b-zavdi» a b c x) (k : ¬a ∨ ¬b ∨ ¬c) : (participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    (¬x) := by
  refine ⟨by decide, ?_⟩
  unfold extendsAll at *
  grind

theorem single : (participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    (¬(∀ a b c x : Prop, (x → a) → extendsAll «rabbi-yaakov-b-zavdi» a b c x)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have t := h True False False True (by simp)
  simp [extendsAll] at t

end Talmud.SubsequentRitesAnalogy
