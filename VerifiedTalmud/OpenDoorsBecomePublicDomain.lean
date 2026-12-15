import VerifiedTalmud.Catalog
/-! 1:1:20. The first flag says the doors are open, the second that they open on the public road. Locked, their place is private domain. Rebbi Hoshaia is the baraita teacher (Hoshaia Rabbah). The inputs are the drop in handbreadths and the horizontal run in cubits. The street descends ten handbreadths within three cubits, so it needs no door frame. -/
namespace Talmud.OpenDoorsBecomePublicDomain
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "הוֹשַׁעְיָה.", "פְּתָחִים", "פְּתוּחִין", "לִרְשׁוּת", "הָרַבִּים.", "נִפְתָחִים", "נַעֲשֶׂה", "מְקוֹמָם", "רְשׁוּת", "הָרַבִּים.", "נִנְעָלִים", "נַעֲשֶׂה", "מְקוֹמָם", "רְשׁוּת", "הַיָּחִיד.", "מְבוֹאוֹת", "הַמְפוּלָּשׁוֹת", "לַיָּם", "כִּמְפוּלָּשִׁין", "לְבִקְעָה.", "וְהָהֵן", "שְׁקָקָה", "דְרִבִּי", "חָנִין", "לֹא", "צָרִיךְ", "צוּרַת", "פֶּתַח.", "שֶׁהוּא", "כְמִתְלַקֵּט", "עֲשָׂרָה", "טְפָחִים", "מִתּוֹךְ", "שָׁלֹשׁ.", "תְּקָנָה", "תִיקְנוּ", "בוֹ", "כְּדֵי", "לְהַתִּיר", "בָּתִּים", "שֶׁלְּמַטָּן."]

abbrev isPublicDomain (doorOpen opensOnRoad : Bool) : Bool := doorOpen && opensOnRoad
abbrev needsDoorFrame (dropHandbreadths runCubits : Nat) : Bool := !(dropHandbreadths ≥ 10 && runCubits ≤ 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 1).take 2 = ["רִבִּי", "הוֹשַׁעְיָה."]) else
  if p = «rebbi-hanin» then decide ((words.drop 24).take 2 = ["דְרִבִּי", "חָנִין"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rebbi-hanin» = true ∧
     (words.drop 7).take 10 = ["נִפְתָחִים", "נַעֲשֶׂה", "מְקוֹמָם", "רְשׁוּת", "הָרַבִּים.", "נִנְעָלִים", "נַעֲשֶׂה", "מְקוֹמָם", "רְשׁוּת", "הַיָּחִיד."]) ∧
    (isPublicDomain a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rebbi-hanin» = true ∧
     (words.drop 23).take 7 = ["שְׁקָקָה", "דְרִבִּי", "חָנִין", "לֹא", "צָרִיךְ", "צוּרַת", "פֶּתַח."]) ∧
    (needsDoorFrame 10 3 = false ∧ needsDoorFrame 9 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OpenDoorsBecomePublicDomain
