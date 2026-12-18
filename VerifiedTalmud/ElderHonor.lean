import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ElderHonor
open Catalog
set_option autoImplicit false

def rose (p : Person) (e s r : Prop) := p=«rabbi-meir» ∧ (e ∧ ¬s ∧ r)

def attribution14 : List String := ["רִבִּי", "מֵאִיר", "חֲמֵי", "אֲפִילוּ", "סָב", "עַם", "הָאָרֶץ", "וּמֵקִים", "לֵיהּ", "מִן", "קוֹמוֹי", "וְאָמַר", "לֹא", "מַגָּן", "מַאֲרִיךְ", "יָמִים.", "רִבִּי", "חֲנִינָא", "מָחֵי", "מָאן", "דְּלָא", "קָאִים", "מִקּוֹמוֹי", "וַהֲוָה", "אֲמַר", "לֵיהּ", "כִּי", "בָעִיתָה", "מְבַטְּלָה", "דְּאוֹרָיְתָא.", "אָמַר", "רִבִּי", "סִימוֹן", "אָמַר", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "מִפְּנֵי", "שֵׂיבָה", "תָקוּם", "וְהָדַרְתָּ", "פְּנֵי", "זָקֵן", "וְיָרֵאתָ", "מֵּאֱלֹהֶיךְ", "אֲנִי", "יי.", "אֲנִי", "הוּא", "שֶׁקִיַימְתִּי", "עֲמִידַת", "זָקֵן", "תְּחִילָּה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution14.drop 16).take 2 = ["רִבִּי", "חֲנִינָא"]) else
  if p = «rabbi-simon» then decide ((attribution14.drop 31).take 2 = ["רִבִּי", "סִימוֹן"]) else
  false

theorem necessity (e s r : Prop) (x : rose «rabbi-meir» e s r) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-simon» = true) ∧
    (¬(r → s) ∧ ¬(e → s)) := by
  refine ⟨by decide, ?_⟩
  unfold rose at *
  grind

theorem sufficiency (e s r : Prop) (x : rose «rabbi-meir» e s r) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-simon» = true) ∧
    ((e → r) ∧ ¬rose «rabbi-meir» e s (¬r) ∧ ¬(¬s → ¬r)) := by
  refine ⟨by decide, ?_⟩
  unfold rose at *
  grind

end Talmud.ElderHonor
