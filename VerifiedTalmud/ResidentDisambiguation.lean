import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ResidentDisambiguation
open Catalog
set_option autoImplicit false

def reading (r h t : Prop) := ((r → h ∧ t) ∧ (¬r → t))

def attribution5 : List String := ["וּמוּפְנֶה", "הוּא.", "וַהֲלֹא", "דְרוּשָׁה", "הִיא.", "כְּהָדָא", "דְתַנֵּי.", "תּוֹשָׁב", "זֶה", "קָנוּי", "קִנְיַין", "עוֹלָם.", "שָׂכִיר", "זֶה", "קָנוּי", "קִנְיַין", "שָָׁנִים.", "יֹאמַר", "תּוֹשָׁב.", "מַה", "תַלְמוּד", "לוֹמַר", "שָׂכִיר.", "הַקָּנוּי", "קִנְיַין", "עוֹלָם", "אֵינוֹ", "אוֹכֵל.", "וְהַקָּנוּי", "קִינְיַין", "שָׁנִים", "אוֹכֵל.", "אִילּוּ", "כֵן", "הָיִיתִי", "אוֹמֵר.", "תּוֹשָׁב", "זֶה", "הַקָּנוּי", "קִנְיַין", "שָׁנִים.", "וּכְשֶׁהוּא", "אוֹמֵר", "שָׂכִיר", "בָּא", "הַשָּׂכִיר", "לְלַמֵּד", "עַל", "הַתּוֹשָׁב", "שֶׁהוּא", "קִנְיַין", "עוֹלָם.", "אָמַר", "רִבִּי", "מַתְּיָה.", "מִּכֵּיוָן", "דִּכְתִיב", "וְכָל", "עָרֵל", "לֹא", "יֹאכַל", "בּוֹ", "כְּמִי", "שֶׁהוּא", "מוּפְנֶה", "מִצַּד", "אֶחָד."]

def participant (p : Person) : Bool :=
  if p = «mathias-resident-hireling» then decide ((attribution5.drop 53).take 2 = ["רִבִּי", "מַתְּיָה."]) else
  false

theorem short (r h t : Prop) (x : reading r h t) : (participant «mathias-resident-hireling» = true) ∧
    (t ∧ (¬h → ¬r)) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

theorem necessity : (participant «mathias-resident-hireling» = true) ∧
    (reading False False True ∧ ¬reading True False True ∧ reading True True True) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

end Talmud.ResidentDisambiguation
