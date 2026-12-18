import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ShoeDirection
open Catalog
set_option autoImplicit false

def shoe (p : Person) (b r : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((b ↔ ¬r))

def attribution2 : List String := ["הלכה:", "נְכָסִים", "שֶׁיֵּשׁ", "לָהֶן", "אַחֵרָיוּת", "כול׳.", "בָּרִאשׁוֹנָה", "הָיוּ", "קוֹנִין", "בִּשְׁלִיפַת", "הַמִּנְעַל.", "הָדָא", "הִיא", "דִכְתִיב", "וְזֹאת", "לְפָנִים", "בְּיִשְׂרָאֵל", "עַל", "הַגְּאוּלָּה", "וְעַל", "הַתְּמוּרָה", "שָׁלַף", "אִישׁ", "נַעֲלוֹ", "וגו׳.", "מִי", "שָׁלַף.", "תַּמָּן", "אָמְרִין.", "רַב", "וְלֵוִי.", "חַד", "אָמַר.", "הַקּוֹנֶה.", "וְחַד", "אָמַר.", "הַמַּקְנֶה.", "וְאַתְיָין", "אִילֵּין", "פְּלוּגְוָותָא", "כְּאִינּוּן", "פְּלוּגְוָותָא.", "דְּתַנֵּי.", "בּוֹעַז", "נוֹתֵן", "לַגּוֹאֵל.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "הַגּוֹאֵל", "נָתַן", "לְבוֹעַז."]

def participant (p : Person) : Bool :=
  if p = «boaz» then decide ((attribution2.drop 43).take 1 = ["בּוֹעַז"]) else
  if p = «rav» then decide ((attribution2.drop 29).take 2 = ["רַב", "וְלֵוִי."]) else
  if p = «levi-b-sisi» then decide ((attribution2.drop 30).take 1 = ["וְלֵוִי."]) else
  false

theorem parallel (b r a c : Prop) (x : shoe «rabbi-yehudah-b-ilai» b r) (h : shoe «rabbi-yehudah-b-ilai» a c) (q : ¬(a ↔ b)) : (participant «boaz» = true ∧
     participant «rav» = true ∧
     participant «levi-b-sisi» = true) ∧
    ((c ↔ b) ∧ (r ↔ a)) := by
  refine ⟨by decide, ?_⟩
  unfold shoe at *
  grind

theorem unassigned (b r : Prop) (x : shoe «rabbi-yehudah-b-ilai» b r) : (participant «boaz» = true ∧
     participant «rav» = true ∧
     participant «levi-b-sisi» = true) ∧
    (∃ a c : Prop, shoe «rabbi-yehudah-b-ilai» a c ∧ ¬(a ↔ b) ∧ (c ↔ b)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨r,b,by unfold shoe at * <;> grind⟩

end Talmud.ShoeDirection
