import VerifiedTalmud.Catalog
/-! 15:1:3. Apply the same distinction to each of the palm-leaf containers mentioned. Classify just the three named acts. -/
namespace Talmud.OpeningTheDateContainers
open Catalog

def words : List String := ["תַּנֵּי", "רִבּי", "הוֹשַׁעְיָא.", "חוֹתֶל", "שֶׁלְתְּמָרִים", "וְפַּטֶילַּיָיא", "שֶׁלְתְּמָרִים", "קוֹרֵעַ", "וּמַתִּיר.", "וּבִלְבַד", "שֶׁלֹּא", "יִקְשׁוֹר."]

inductive Act where | tear | untie | tie deriving DecidableEq
abbrev permitted (a : Act) := a != .tie

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 1).take 2 = ["רִבּי", "הוֹשַׁעְיָא."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 3).take 6 = ["חוֹתֶל", "שֶׁלְתְּמָרִים", "וְפַּטֶילַּיָיא", "שֶׁלְתְּמָרִים", "קוֹרֵעַ", "וּמַתִּיר."]) ∧
    (permitted .tear = true ∧ permitted .untie = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Act) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 7).take 5 = ["קוֹרֵעַ", "וּמַתִּיר.", "וּבִלְבַד", "שֶׁלֹּא", "יִקְשׁוֹר."]) ∧
    (permitted a = false ↔ a = .tie) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.OpeningTheDateContainers
