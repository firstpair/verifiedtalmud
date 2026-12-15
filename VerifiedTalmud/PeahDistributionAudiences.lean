import VerifiedTalmud.Catalog
/-! 4:3:2–3. Index the three distribution times chronologically beginning in the morning. Read the final group as elderly gleaners following the supplied translation. -/
namespace Talmud.PeahDistributionAudiences
open Catalog

def paragraph2 : List String := ["הלכה:", "מַהוּ", "אֹבָּעְיוֹת", "אָמַר", "רִבִּי", "בּוֹן", "דְּתֵימַר", "אֵיךְ", "נֶחְפְּשׂוּ", "עֵשָׂיו", "נִבְּעוּ", "מַצְפּוּנָיו."]
def paragraph3 : List String := ["בְּשַׁחַר", "וּבְחַצּוֹת", "וּבְמִנְחָה.", "בְּשַׁחַר", "מִפְּנֵי", "הַמֵּנִיקוֹת.", "וּבְחַצּוֹת", "מִפְּנֵי", "הַתִּינוֹקוֹת.", "וּבְמִנְחָה", "מִפְּנֵי", "הַנְּמוּשׁוֹת."]

def words : List String := paragraph2 ++ paragraph3
inductive Audience where | nursing | children | elderly deriving DecidableEq
open Audience
abbrev schedule := [nursing, children, elderly]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 4).take 2 = ["רִבִּי", "בּוֹן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 1).take 11 = ["מַהוּ", "אֹבָּעְיוֹת", "אָמַר", "רִבִּי", "בּוֹן", "דְּתֵימַר", "אֵיךְ", "נֶחְפְּשׂוּ", "עֵשָׂיו", "נִבְּעוּ", "מַצְפּוּנָיו."] ∧
     (words.drop 15).take 3 = ["בְּשַׁחַר", "מִפְּנֵי", "הַמֵּנִיקוֹת."]) ∧
    (schedule.head? = some nursing) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 18).take 6 = ["וּבְחַצּוֹת", "מִפְּנֵי", "הַתִּינוֹקוֹת.", "וּבְמִנְחָה", "מִפְּנֵי", "הַנְּמוּשׁוֹת."]) ∧
    (schedule[1]? = some children ∧ schedule[2]? = some elderly ∧ schedule.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeahDistributionAudiences
