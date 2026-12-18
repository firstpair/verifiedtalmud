import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RestrictiveTrust
open Catalog

/- SOURCE: Jerusalem Talmud Demai 6:8:3.
MODELING: Compare Rabbi’s positive reliance for a specified source and restriction with the sages’ nonreliance. Leave spontaneous statements open. -/

def positive (p : Person) (sourceNamed : Prop) (restriction : Prop) (rely : Prop) := p=rabi ∧ (sourceNamed ∧ restriction → rely)

def neutral (rely : Prop) := ¬rely

def attribution3 : List String := ["תַּנִּי", "גּוֹי", "שֶׁהָיָה", "צוֹוֵחַ", "וְאוֹמֵר", "בּוֹאוּ", "וּטְלוּ", "לָכֶם", "מִמֶּנִּי", "פֵּירוֹת", "הֶן", "פֵּירוֹת", "עָרְלָה", "הֵן", "נֶטַע", "רְבָעִי", "אֵינוֹ", "נֶאֱמָן.", "אִם", "אָמַר", "מִגּוֹי", "פְּלוֹנִי", "הֵבֵאתִים", "נֶאֱמָן", "לְהַחֲמִיר", "דִּבְרֵי", "רִבִּי.", "וַחֲכָמִים", "אוֹמְרִים", "דִּבְרֵי", "הַגּוֹי", "לֹא", "מַעֲלִין", "וְלֹא", "מוֹרִידִין.", "רִבִּי", "יוּדָן", "בְּעֵי", "הָיָה", "צוֹוֵחַ", "לְפִי", "תוּמּוֹ.", "רִבִּי", "יוּדָן", "בְּעֵי", "מִמָּה", "דְּתֵימָא", "כּוּתִי", "כְגוֹי.", "דְּאִיתְפַּלְּגוּן", "כּוּתִי", "כְגוֹי", "דִּבְרֵי", "רִבִּי.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "כּוּתִי", "כְ[יִשְׂרָאֵל]", "לְכָל", "דָּבָר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((attribution3.drop 35).take 4 = ["רִבִּי", "יוּדָן", "בְּעֵי", "הָיָה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution3.drop 54).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem disputedGround (sourceNamed : Prop) (restriction : Prop) (rely : Prop) : (participant «rabbi-yudan» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (neutral rely → (¬positive rabi sourceNamed restriction rely ↔ sourceNamed ∧ restriction)) := by
  refine ⟨by decide, ?_⟩
  unfold positive neutral at *
  grind

theorem limitedForce (sourceNamed : Prop) : (participant «rabbi-yudan» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (¬sourceNamed → positive rabi sourceNamed True True ∧ positive rabi sourceNamed True False) := by
  refine ⟨by decide, ?_⟩
  unfold positive at *
  grind

end Talmud.RestrictiveTrust
