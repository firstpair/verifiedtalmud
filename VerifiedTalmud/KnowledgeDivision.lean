import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.KnowledgeDivision
open Catalog
set_option autoImplicit false

def classification (k u : Prop) := (u ↔ ¬k)

def attribution5 : List String := ["תַּנֵּי.", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר.", "נֶאֶמְרָה", "כַפָּרָה", "בִּפְנִים", "וְנֶאֶמְרָה", "כַפָּרָה", "בַּחוּץ.", "מַה", "כַפָּרָה", "הָאֲמוּרָה", "בִּפְנִים", "בֶּן", "הַבָּקָר", "מְכַפֵּר", "עַל", "שׁוֹפָכֵי", "דָמִים.", "אַף", "כַפָּרָה", "אֲמוּרָה", "בַּחוּץ", "בֶּן", "הַבָּקָר", "מְכַפֵּר", "עַל", "שׁוֹפָכֵי", "דָמִים.", "כָּאן", "בְשׁוֹגֵג.", "כָּאן", "בְּמֵזִיד.", "שַׁנְיָיא", "הִיא", "עֶגְלָה", "עֲרוּפָה", "בֵּין", "שׁוֹגֵג", "בֵּין", "מֵזִיד.", "אָמַר", "רִבִּי", "יוֹסֵה.", "כָּאן", "עַל", "חֵט", "יָדוּעַ.", "וְכָאן", "עַל", "חֵט", "שֶׁאֵינוֹ", "יָדוּעַ."]

def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-atonement» then decide ((attribution5.drop 1).take 4 = ["רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 45).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  false

theorem intent (a b : Prop) : (participant «eliezer-ben-yaakov-atonement» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((classification a True ∧ classification b True) ↔ ¬(a ∨ b)) := by
  refine ⟨by decide, ?_⟩
  unfold classification at *
  grind

theorem inadequate (a b u v : Prop) (x : classification a u) (y : classification b v) : (participant «eliezer-ben-yaakov-atonement» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (((u ↔ v) ↔ (a ↔ b)) ∧ ((u ∧ ¬v) ↔ ¬a ∧ b)) := by
  refine ⟨by decide, ?_⟩
  unfold classification at *
  grind

end Talmud.KnowledgeDivision
