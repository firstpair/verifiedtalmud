import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HeaveMistake
open Catalog
set_option autoImplicit false

def whole (p : Person) (e h : Prop) := p=«rav-zera» ∧ (h → e)

def attribution3 : List String := ["וְלֹא", "כֵן", "אָמַר", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "שׁוֹגֵג", "בְּחֵלֶב", "מֵזִיד", "בְּקָרְבָּן", "מַתְרִין", "בּוֹ", "וְלוֹקֶה", "וּמֵבִיא", "קָרְבָּן.", "וֶאֱמוֹר", "אַף", "הָכָא", "מֵזִיד", "בִּתְרוּמָה", "וְשׁוֹגֵג", "בְּחוֹמֶשׁ", "יִתְרוּ", "בוֹ", "וְיִלְקֶה", "וְיָבִיא", "חוֹמֶשׁ.", "אָמַר", "רִבִּי", "זְעִירָא", "גְּזֵירַת", "הַכָּתוּב", "הִיא.", "וְאִישׁ", "כִּי", "יֹאכַל", "קוֹדֶשׁ", "בִּשְׁגָגָה", "שֶׁתְּהֵא", "כָּל", "אֲכִילָתוֹ", "בִשְׁגָגָה.", "כְּמֵזִיד", "בִּסְפֵיקוֹ", "כְשׁוֹגֵג", "בְּוַדָּאוֹ.", "אָמַר", "רִבִּי", "יוֹסֵי", "הָדָא", "אָמְרָה", "הַשָּׁב", "לוֹ", "מִידִיעָתוֹ.", "חַיָיב", "עַל", "שִׁגְּגָתָהּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution3.drop 3).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution3.drop 5).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution3.drop 49).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem challenge (e f : Prop) (x : whole «rav-zera» e f) (a : ¬e) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (¬f ∧ ¬(¬e → f)) := by
  refine ⟨by decide, ?_⟩
  unfold whole at *
  grind

theorem independence (e : Prop) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((whole «rav-zera» e True ∧ whole «rav-zera» e False) ↔ e) := by
  refine ⟨by decide, ?_⟩
  unfold whole at *
  grind

end Talmud.HeaveMistake
