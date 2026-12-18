import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CouchSequence
open Catalog
set_option autoImplicit false

def due (p : Person) (g c t : Nat) := g≤c ∧ (p=«rabbi-eliezer-b-hyrcanus» ∧ g≤t ∨ p=«rabbi-yehoshua-b-hananyah» ∧ c≤t)

def attribution6 : List String := ["מֵאֵימָתַי", "כוֹפִין", "אֶת", "הַמִּיטּוֹת", "מִשֶּׁיָּצָא", "הַמֵּת", "מִפֶּתַח", "הֶחָצֵר", "דִּבְרֵי", "רִבִּי", "אֱלִיעֶזֶר.", "וְרִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר", "מִשֶּׁיִּסָּתֵם", "הַגּוֹלָל.", "וּכְשֶׁמֵּת", "רַבָּן", "גַּמְלִיאֵל", "כֵּיוָן", "שֶׁיָּצָא", "מִפֶּתַח", "הֶחָצֵר", "אָמַר", "רִבִּי", "אֱלִיעֶזֶר", "לְתַלְמִידָיו", "כְּפוּ", "אֶת", "הַמִּיטּוֹת.", "וּכְשֶׁנִּסְתַּם", "הַגּוֹלָל", "אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "כְּפוּ", "אֶת", "הַמִּיטּוֹת.", "אָמְרוּ", "לוֹ", "כְּבָר", "[כְּפִינוּם]", "עַל", "פִּי", "הַזָּקֵן.", "בְּעֶרֶב", "שַׁבָּת", "הוּא", "זוֹקֵף", "אֶת", "מִיטָּתוֹ.", "וּבְמוֹצָאֵי", "שַׁבָּת", "הוּא", "כוֹפָן."]

def participant (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((attribution6.drop 16).take 3 = ["וּכְשֶׁמֵּת", "רַבָּן", "גַּמְלִיאֵל"]) else
  false

theorem interval (g c t : Nat) : (participant «rabban-gamliel» = true) ∧
    ((due «rabbi-eliezer-b-hyrcanus» g c t ∧ ¬due «rabbi-yehoshua-b-hananyah» g c t) ↔ g≤t ∧ t<c) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold due at *
  grind

theorem agreement (g c : Nat) (x : g≤c) : (participant «rabban-gamliel» = true) ∧
    ((due «rabbi-eliezer-b-hyrcanus» g c g ↔ due «rabbi-yehoshua-b-hananyah» g c g) ↔ g=c) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold due at *
  grind

end Talmud.CouchSequence
