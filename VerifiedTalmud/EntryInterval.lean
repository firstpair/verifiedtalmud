import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 9:1:4. Ishmael counts seven years of conquest and seven of division. Phineas son of Abun proposes a frequency rationale, partly restored in brackets.
MODEL: Compare independent exclusions, not positive authorizations. Years numbered from one. Treat frequency during fourteen years as the restored premise only.
-/
namespace Talmud.EntryInterval
open Catalog

def excludes (v : Person) (year : Nat) (frequent : Prop) :=
  if v = «rabbi-yishmael-b-elisha» then year ≤ 7+7 else frequent

def attribution4 : List String := ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "בְשֵׁם", "רִבִּי", "זְעִירָא.", "[חָלָל", "וְלֹא", "מְפַרְפֵּר.]", "חָלָל", "וְלֹא", "מְפַרְכֵּס.", "רָאוּהוּ", "מְפַרְפֵּר", "כָּאן", "וּבָא", "לְאַחַר", "זְמָן", "וְלֹא", "מְצָאוֹ.", "אֲנִי", "אוֹמֵר.", "נַעֲשׂוּ", "לֹו", "נִיסִּים", "[וְחָיָיה].", "רָאוּהוּ", "מְפַרְכֵּס", "כָּאן", "וּבָא", "וּמְצָאוֹ", "מֵת", "בְּמָקוֹם", "אַחֵר.", "מוֹדְדִין", "מִמָּקוֹם", "שֶׁנִּמְצָא.", "אֲשֶׁר", "יי", "אֱלֹהֶיךְ", "נוֹתֵן", "לְךָ.", "פְּרָט", "לְחוּצָה", "לָאָרֶץ.", "לְרִשְׁתָּהּ.", "פְּרָט", "לִירוּשָׁלֵם", "שֶׁהִיא", "לְכָל", "הַשְּׁבָטִים.", "וּכְרִבִּי", "יִשְׁמָעֵאל.", "דְּרִבִּי", "יִשְׁמָעֵאל", "אָמַר.", "כָּל", "בִּיאוֹת", "שֶׁנֶּאֶמְרוּ", "בַתּוֹרָה", "לְאַחַר", "אַרְבַּע", "עֶשְׂרֶה", "שָׁנָה", "נֶאֶמְרוּ.", "שֶׁבַע", "שֶׁכִּיבְּשׁוּ", "וְשֶׁבַע", "שֶׁחִילְּקוּ.", "אָמַר", "רִבִּי", "פִינְחָס", "בֵּירִבִּי", "בּוּן.", "נֹאמַר", "כָּל", "אוֹתָן", "אַרְבַּע", "עֶשְׂרֶה", "שָׁנָה", "[לֹא", "הָיוּ", "עוֹרְפִים.", "דִּכְתִיב", "כִּי", "יִמָּצֵא.", "לֹא", "בְּשָׁעָה", "שֶׁהֵן", "מְצוּיִין.", "וְכָל", "אוֹתָן", "אַרְבַּע", "עֶשְׂרֶה", "שָׁנָה", "מְצוּיִים]", "הָיוּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution4.drop 0).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  if p = «rav-zera» then decide ((attribution4.drop 5).take 2 = ["רִבִּי", "זְעִירָא."]) else
  false

theorem initial (y : Nat) (f : Prop) (h : y ≤ 14) (k : f) :
    (participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rav-zera» = true) ∧
    (excludes «rabbi-yishmael-b-elisha» y f ∧ excludes «rebbi-phineas-b-rebbi-abun» y f) := by
  refine ⟨by decide, ?_⟩
  simp [excludes,h,k]

theorem divergence (y : Nat) (f : Prop) :
    (participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rav-zera» = true) ∧
    ((excludes «rebbi-phineas-b-rebbi-abun» y f ∧ ¬ excludes «rabbi-yishmael-b-elisha» y f)
    ↔ 15 ≤ y ∧ f) := by
  refine ⟨by decide, ?_⟩
  simp [excludes, «rabbi-yishmael-b-elisha», «rebbi-phineas-b-rebbi-abun»]
  grind

theorem boundary (f : Prop) :
    (participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rav-zera» = true) ∧
    (excludes «rabbi-yishmael-b-elisha» 14 f ∧ ¬ excludes «rabbi-yishmael-b-elisha» 15 f ∧
    (excludes «rebbi-phineas-b-rebbi-abun» 14 f ↔ excludes «rebbi-phineas-b-rebbi-abun» 15 f)) := by
  refine ⟨by decide, ?_⟩
  simp [excludes, «rabbi-yishmael-b-elisha», «rebbi-phineas-b-rebbi-abun»]

end Talmud.EntryInterval
