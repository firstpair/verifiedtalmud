import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SinaiIntervals
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 9:3:2.
MODELING: Compare numbers of periods for later generations, separately from the reported Sinai cases. No choice between the endpoints assigned. -/

def endpoints (p : Person) (count : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (count=4 ∨ count=6)

def fixed (p : Person) (count : Nat) := p=Person.akiva ∧ count=5

def attribution2 : List String := ["הלכה:", "ג׳.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "מִסִּינַי", "לָמְדוּ.", "יָרַד", "מֹשֶׁה", "בַּשְּׁלִישִׁי", "בַשַּׁבָּת.", "אָמַר", "לָהֶן.", "הֱיוּ", "נְכוֹנִים", "לִשְׁלשֶׁת", "יָמִים", "אַל", "תִּגְּשׁוּ", "אֶל", "אִשָּׁה.", "כָּל", "מִי", "שֶׁפִּירֵשׁ", "בַּשְּׁלִישִׁי.", "יֵשׁ", "כָּאן", "(שְׁלִישִׁי)", "לֵיל", "רְבִיעִי", "וּרְבִיעִי", "לֵיל", "חֲמִישִּׁי", "וַחֲמִישִּׂי.", "בַּשִּׁישִׁי", "פָּלְטָה", "בַלַּיְלָה", "טְמֵאָה", "בַיּוֹם", "טְהוֹרָה.", "כָּל", "מִי", "שֶׁפִּירֵשׁ", "בָּרְבִיעִי.", "יֵשׁ", "כָּאן", "רְבִיעִי", "לֵיל", "חֲמִישִּׁי", "וַחֲמִישִּׂי.", "בַּשִּׁישִׁי", "פָּלְטָה", "בַלַּיְלָה", "טְמֵאָה", "בַיּוֹם", "טְהוֹרָה.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "זוֹ", "בְסִינַי.", "אֲבָל", "לְדוֹרוֹת", "אוֹ", "בְאַרְבַּע", "אוֹ", "בְשֵׁשׁ.", "רִבִּי", "עֲקִיבָה", "אוֹמֵר.", "לְעוֹלָם", "הֵן", "חָמֵשׁ.", "וְכֵן", "לְדוֹרוֹת."]

def participant (p : Person) : Bool :=
  if p = «moses» then decide ((attribution2.drop 7).take 2 = ["יָרַד", "מֹשֶׁה"]) else
  false

theorem noCommonCount (count : Nat) : (participant «moses» = true) ∧
    (endpoints «rabbi-yochanan-b-napacha» count → ¬fixed Person.akiva count) := by
  refine ⟨by decide, ?_⟩
  unfold endpoints fixed at *
  grind

theorem midpointRelation (count : Nat) (other : Nat) : (participant «moses» = true) ∧
    (endpoints «rabbi-yochanan-b-napacha» count → endpoints «rabbi-yochanan-b-napacha» other → count≠other → count+other=2*5 ∧ fixed Person.akiva 5) := by
  refine ⟨by decide, ?_⟩
  unfold endpoints fixed at *
  grind

end Talmud.SinaiIntervals
