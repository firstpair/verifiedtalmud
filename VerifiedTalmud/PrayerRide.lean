import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PrayerRide
open Catalog
set_option autoImplicit false

/- The anonymous rule requires dismounting exactly with an available helper.
   Encode a rule by the occasions it requires dismounting. -/
def staysMounted (speaker : Person) (rule : Prop → Prop) :=
  speaker = «rabi» ∧ ∀ helper, ¬rule helper

def attribution2 : List String := ["הלכה:", "תַּנִּי", "הָיָה", "רָכוּב", "עַל", "הַחֲמוֹר", "אִם", "יֵשׁ", "לוֹ", "מִי", "לֶאֱחוֹז", "בַּחֲמוֹרוֹ.", "יוֹרֵד", "וּמִתְפַּלֵּל", "לְמַטָּן.", "וְאִם", "לַאו", "מִתְפַּלֵּל", "בִּמְקוֹמוֹ.", "רִבִּי", "אוֹמֵר", "בֵּין", "כַּךְ", "וּבֵין", "כַּךְ", "מִתְפַּלֵּל", "בִּמְקוֹמוֹ", "שֶׁכַּךְ", "לִבּוֹ", "מְיוּשָּׁב.", "רִבִּי", "יוּדָה", "בֶּן", "פָּזִי", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "הֲלָכָה", "כְּרִבִּי."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution2.drop 30).take 4 = ["רִבִּי", "יוּדָה", "בֶּן", "פָּזִי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution2.drop 35).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem divergence (rule : Prop → Prop) (h : staysMounted «rabi» rule) (helper : Prop) :
    (participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (¬(rule helper ↔ helper) ↔ helper) := by
  refine ⟨by decide, ?_⟩
  simp [h.2 helper]

theorem needs_helper_test :
    (participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (∃ f g : Prop → Prop, staysMounted «rabi» f ∧ (∀ x, g x ↔ x) ∧
    (f False ↔ g False) ∧ ¬(f True ↔ g True)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun _ => False,fun x => x,by simp [staysMounted]⟩

end Talmud.PrayerRide
