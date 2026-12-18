import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LayLeader
open Catalog
set_option autoImplicit false

def escort (authority : Person) (i a p : Prop) := authority=«rabbi-yose-b-chalafta» ∧ ((i → ¬p) ∧ (a → i))

def attribution1 : List String := ["משנה:", "מְסָרוֹ", "לְמִי", "שֶׁהוּא", "מוֹלִיכוֹ.", "הַכֹּל", "כְּשֵׁרִין", "לְהוֹלִיכוֹ", "אֶלָּא", "שֶׁעָשׂוּ", "כֹּהֲנִים", "גְּדוֹלִים", "קֶבַע", "וְלֹא", "הָיוּ", "מַנִּיחִין", "יִשְׂרָאֵל", "לְהוֹלִיכוֹ.", "אָמַר", "רַבִּי", "יוֹסֵי", "מַעֲשֶׂה", "וְהוֹלִיכוֹ", "עַרְשְׂלָא", "מִצִּיפּוֹרִין", "וְיִשְׂרָאֵל", "הָיָה:"]

def participant (p : Person) : Bool :=
  if p = «arsela-of-sepphoris» then decide ((attribution1.drop 23).take 2 = ["עַרְשְׂלָא", "מִצִּיפּוֹרִין"]) else
  false

theorem exception (i a p : Prop) (x : escort «rabbi-yose-b-chalafta» i a p) (q : a) : (participant «arsela-of-sepphoris» = true) ∧
    (i ∧ ¬p) := by
  refine ⟨by decide, ?_⟩
  unfold escort at *
  grind

theorem limit (i p : Prop) : (participant «arsela-of-sepphoris» = true) ∧
    ((escort «rabbi-yose-b-chalafta» i False p ∨ escort «rabbi-yose-b-chalafta» i True p) ↔ ¬(i ∧ p)) := by
  refine ⟨by decide, ?_⟩
  unfold escort at *
  grind

end Talmud.LayLeader
