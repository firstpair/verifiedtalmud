import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.VinegarAndWheatCost
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 6:1:5.
MODELING: Use a positive principal and positive additional fifth in common units without assuming a calculation convention. Compare the sages' wheat payment with their stated agreement with Rabbi for vinegar after dipping. -/

def sages (principal : Nat) (fifth : Nat) (wheat : Nat) (vinegar : Nat) := 0<principal ∧ 0<fifth ∧ wheat=principal ∧ vinegar=principal+fifth

def rebbi (p : Person) (principal : Nat) (fifth : Nat) (wheat : Nat) := p=rabi ∧ wheat=principal+fifth

def attribution5 : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "הַמְּגַמֵּעַ", "חוֹמֶץ", "שֶׁל", "תְּרוּמָה", "לוֹקֶה.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "הַכּוֹסֵס", "חִיטָּה", "שֶׁל", "תְּרוּמָה", "לוֹקֶה.", "תַּנֵּי", "הַכּוֹסֵס", "אֶת", "הַחִיטָּה", "שֶׁל", "תְּרוּמָה", "מְשַׁלֵּם", "אֶת", "הַקֶּרֶן", "וְאֵינוֹ", "מְשַׁלֵּם", "אֶת", "הַחוֹמֶשׁ.", "רִבִּי", "אוֹמֵר", "אֲנִי", "אוֹמֵר", "שֶׁמְּשַׁלֵּם", "קֶרֶן", "וְחוֹמֶשׁ.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "אִימִּי", "מוֹדִין", "חֲכָמִים", "לְרִבִּי", "בִּמְגַמֵּעַ", "חוֹמֶץ", "שֶׁל", "תְּרוּמָה", "אַחַר", "טִיבְלוֹ", "שֶׁהוּא", "מְשַׁלֵּם", "קֶרֶן", "וְחוֹמֶשׁ", "שֶׁהַחוֹמֶץ", "מְיַשֵּׁב", "אֶת", "הַנֶּפֶשׁ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution5.drop 0).take 6 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "הַמְּגַמֵּעַ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 12).take 4 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן", "הַכּוֹסֵס"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution5.drop 40).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-ammi» then decide ((attribution5.drop 43).take 2 = ["רִבִּי", "אִימִּי"]) else
  false

theorem exactDisagreement (principal : Nat) (fifth : Nat) (wheat : Nat) (vinegar : Nat) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-ammi» = true) ∧
    (sages principal fifth wheat vinegar → ∀ cost : Nat, rebbi rabi principal fifth cost → cost-wheat=fifth ∧ wheat<cost) := by
  refine ⟨by decide, ?_⟩
  unfold sages rebbi at *
  grind

theorem agreementAcrossCategories (principal : Nat) (fifth : Nat) (wheat : Nat) (vinegar : Nat) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-ammi» = true) ∧
    (sages principal fifth wheat vinegar → rebbi rabi principal fifth vinegar ∧ vinegar>wheat) := by
  refine ⟨by decide, ?_⟩
  unfold sages rebbi at *
  grind

end Talmud.VinegarAndWheatCost
