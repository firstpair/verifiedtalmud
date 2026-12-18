import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GrainDescent
open Catalog
set_option autoImplicit false

def kinds (p : Person) (w z b : Nat) := p=«rabbi-yonah» ∧ (w=z ∧ z≠b)

def attribution3 : List String := ["הַחִטִּים", "וְהַזְּוָנִין", "אֵינָן", "כִּלְאַיִם", "זֶה", "בְזֶה.", "הָא", "עִם", "הַשְּׂעוֹרִים", "כִּלְאַיִם.", "הַחִטִּים", "וְהַזְּוָנִין", "אֵינָן", "כִּלְאַיִם", "זֶה", "בְזֶה", "דָּבָר", "שֶׁאֵינוֹ", "אוֹכֶל", "הֲוִינָן", "מַטְעֵי", "וּמַתְנֵי", "כִלְאַיִם.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "זַבְדָּא", "שֶׁכֵּן", "מְקוֹמוֹת", "מְקַיְימִין", "אוֹתָן", "לְיוֹנִים.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "זַבְדָּא", "כְּרִבִּי", "לִיעֶזֶר", "דְּתַנִּינָן", "תַּמָּן", "הַמְקַיֵים", "קוֹצִים", "בַּכֶּרֶם", "רִבִּי", "לִיעֶזֶר", "אוֹמֵר", "קִידֵּשׁ.", "וַחֲכָמִים", "אוֹמְרִים", "לֹא", "קִידֵּשׁ.", "אָמַר", "רִבִּי", "אַבָּהוּ", "טַעֲמָא", "דְּרִבִּי", "לִיעֶזֶר", "שֶׁכֵּן", "מְקוֹמוֹת", "מְקַיְימִין", "אוֹתָן", "לִגְמָלִים", "בַּעֲרָבִיָּא.", "מַה", "דְּרַבָּנִין", "סָבְרִין", "מֵימַר", "אֵין", "מְקוֹמוֹת", "מְקַיְימִין", "אוֹתָן", "לִגְמָלִים", "בַּעֲרָבִיָּא", "וְיִבְדְּקוּ.", "רַבָּנִין", "אָמְרִין", "מָקוֹם", "שֶׁמְּקַיְימִין", "אוֹתָן", "אֲסוּרִין.", "וּמָקוֹם", "שֶׁאֵין", "מְקַיְימִין", "אוֹתָן", "מוּתָּרִין.", "מַה", "טַעֲמָא", "דְּרִבִּי", "לִיעֶזֶר", "מִכֵּיוָן", "שֶׁמְּקַיְימִין", "אוֹתָן", "בְּמָקוֹם", "אֶחָד", "נֶאֱסוֹר", "מִינָן", "בְּכָל", "מָקוֹם", "שֶׁהוּא.", "וְלֹא", "רִבִּי", "בָּא", "בַּר", "זַבְדָּא", "כְּרִבִּי", "לִיעֶזֶר.", "תַּמָּן", "אֵין", "דֶּרֶךְ", "בְּנֵי", "אָדָם", "לְהָבִיא", "קַרְנַיִם", "מִמָּקוֹם", "לְמָקוֹם.", "בְּרַם", "הָכָא", "דֶּרֶךְ", "בְּנֵי", "אָדָם", "לְהָבִיא", "זְוָנִין", "מִמָּקוֹם", "לְמָקוֹם."]

def participant (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((attribution3.drop 24).take 5 = ["רִבִּי", "בָּא", "בַּר", "זַבְדָּא", "שֶׁכֵּן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution3.drop 45).take 3 = ["רִבִּי", "לִיעֶזֶר", "אוֹמֵר"]) else
  if p = «rabbi-abahu» then decide ((attribution3.drop 54).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem infer (w z b : Nat) (x : kinds «rabbi-yonah» w z b) : (participant «rebbi-abba-b-zavida» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-abahu» = true) ∧
    (w≠b ∧ kinds «rabbi-yonah» z w b) := by
  refine ⟨by decide, ?_⟩
  unfold kinds at *
  grind

theorem test (w z b t : Nat) (x : kinds «rabbi-yonah» w z b) : (participant «rebbi-abba-b-zavida» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-abahu» = true) ∧
    ((kinds «rabbi-yonah» w z t ↔ kinds «rabbi-yonah» z w t) ∧ (w=t ↔ z=t)) := by
  refine ⟨by decide, ?_⟩
  unfold kinds at *
  grind

end Talmud.GrainDescent
