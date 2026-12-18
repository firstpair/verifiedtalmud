import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OutsideContract
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:8:3.
MODELING: Ila construes the other-town exception as removing attachment restrictions but preserving the contract requirement. Assume work at the workers’ premises. -/

def outsideContract (p : Person) (contract : Prop) (away : Prop) (detached : Prop) := p=«rabbi-ila-jerusalem» ∧ (contract ∧ (away ∨ detached))

def attribution3 : List String := ["תַּנֵּי.", "אוּמָנִין", "גּוֹיִם", "שֶׁהָיוּ", "עוֹשִׂין", "עִם", "יִשְׂרָאֵל.", "בְּתוֹךְ", "בֵּיתוֹ", "שֶׁלְּיִשְׂרָאֵל", "אָסוּר", "וּבְתוֹךְ", "בָּתֵּיהֶן", "מוּתָּר.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָעְזָר.", "בַּמֶּה", "דְבָרִים", "אֲמוּרִין.", "בְּקִיבּוֹלֶת.", "אֲבָל", "בִּשְׂכִיר", "יוֹם", "אָסוּר.", "בַּמֶּה", "דְבָרִים", "אֲמוּרִין.", "בְּתָלוּשׁ", "מִן", "הַקַּרְקַע.", "אֲבָל", "בִּמְחוּבָּר", "לַקַּרְקַע", "אָסוּר.", "בְּעִיר", "אֲחֶרֶת", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "מוּתָּר.", "מָהוּ", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ.", "בֵּין", "בְּתָלוּשׁ", "בֵּין", "בִּמְחוּבָּר.", "בֵּין", "בְּשָׂכִיר", "בֵּין", "בְּקִיבּוֹלֶת.", "אָמַר", "רִבִּי", "אִילָּא.", "בֵּין", "בְּתָלוּשׁ", "בֵּין", "בִּמְחוּבָּר.", "וּבִלְבַד", "בְּקִיבּוֹלֶת.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "בַּרְקָנָא", "בְשֵׁם", "רִבִּי", "אָחָא.", "בְּשַׁבָּת", "וּבְאֵבֶל", "וּבַעֲבוֹדָה", "זָרָה", "הֲלָכָה", "כְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((attribution3.drop 14).take 5 = ["אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָעְזָר."]) else
  false

theorem criterion (contract : Prop) (detached : Prop) : (participant «rabbi-shimon-b-elazar» = true) ∧
    (outsideContract «rabbi-ila-jerusalem» contract True detached ∧ ¬outsideContract «rabbi-ila-jerusalem» contract False detached ↔ contract ∧ ¬detached) := by
  refine ⟨by decide, ?_⟩
  unfold outsideContract at *
  grind

theorem consequence (contract : Prop) (detached : Prop) : (participant «rabbi-shimon-b-elazar» = true) ∧
    (¬outsideContract «rabbi-ila-jerusalem» contract True detached ↔ ¬contract) := by
  refine ⟨by decide, ?_⟩
  unfold outsideContract at *
  grind

end Talmud.OutsideContract
