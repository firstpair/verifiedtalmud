import VerifiedTalmud.Catalog
/-! 19:6:1. The first flag marks cutting, the second uncovering (periʿa). Cutting without uncovering is as if he did not circumcise. The first flag marks flesh covering most of the corona, the second a fleshy man. Such flesh hinders, and he may not eat teruma; a fleshy man has it fixed for the sake of appearance. -/
namespace Talmud.ShredsThatHinderCircumcision
open Catalog

def words : List String := ["משנה:", "אֵילּוּ", "הֵן", "צִיצִים", "הַמְעַכְּבִין", "אֶת", "הַמִּילָה", "בָּשָׂר", "הַחוֹפֶה", "אֶת", "רֹב", "הָעֲטָרָה", "וְאֵינוֹ", "אוֹכֵל", "בַּתְּרוּמָה.", "אִם", "הָיָה", "בַעַל", "בָּשָׂר", "מְתַקְּנוֹ", "מִפְּנֵי", "מַרְאִית", "הָעָיִן.", "מָל", "וְלֹא", "פָרַע", "אֶת", "הַמִּילָה", "כְּאִילּוּ", "לֹא", "מָל:"]

abbrev circDone (cut uncovered : Bool) : Bool := cut && uncovered
abbrev shredHinders (coversMost fleshy : Bool) : Bool := coversMost || fleshy

theorem textualCase (c : Bool) :
    ((words.drop 23).take 7 = ["מָל", "וְלֹא", "פָרַע", "אֶת", "הַמִּילָה", "כְּאִילּוּ", "לֹא"]) ∧
    (circDone c false = false ∧ circDone true true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 7).take 5 = ["בָּשָׂר", "הַחוֹפֶה", "אֶת", "רֹב", "הָעֲטָרָה"]) ∧
    (shredHinders true false = true ∧ shredHinders false true = true ∧ shredHinders false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShredsThatHinderCircumcision
