import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StandingAtEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 4:1:9.
MODELING: Read מקבלין עדותן as receiving testimony, where English has verdict. Test both requirements at a simultaneous hearing. -/

def witnessRule (p : Person) (receiving : Prop) (witnesses : Prop) := p=«rav-huna» ∧ (receiving → witnesses)

def both (p : Person) (receiving : Prop) (witnesses : Prop) (litigants : Prop) := p=«rabbi-abahu» ∧ (receiving → witnesses ∧ litigants)

def attribution9 : List String := ["רִבִּי", "בָּא", "בְשֵׁם", "רַב", "הוּנָא.", "צְרִיכִין", "הָעֵדִים", "לִהְיוֹת", "עוֹמְדִין", "בְּשָׁעָה", "שֶׁמֵּעִידִין.", "מַה", "טַעַם.", "וְעָמְדוּ", "שְׁנֵי", "הָאֲנָשִׁים.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "אַבָּהוּ.", "אַף", "הַנִּידּוֹנִין", "עוֹמְדִין", "בְּשָׁעָה", "שֶׁמְקַבְּלֵין", "עֵדוּתָן.", "מַה", "טַעַם.", "אֲשֶׁר", "לָהֶם", "הָרִיב", "לִפְנֵי", "יי."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution9.drop 0).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution9.drop 16).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  false

theorem additionalBreach (receiving : Prop) (witnesses : Prop) (litigants : Prop) : (participant «rabbi-abba» = true ∧
     participant «rabbi-yirmeyah» = true) ∧
    (witnessRule «rav-huna» receiving witnesses ∧ ¬both «rabbi-abahu» receiving witnesses litigants ↔ receiving ∧ witnesses ∧ ¬litigants) := by
  refine ⟨by decide, ?_⟩
  unfold witnessRule both at *
  grind

theorem noConverseFailure (receiving : Prop) (witnesses : Prop) (litigants : Prop) : (participant «rabbi-abba» = true ∧
     participant «rabbi-yirmeyah» = true) ∧
    (both «rabbi-abahu» receiving witnesses litigants → witnessRule «rav-huna» receiving witnesses) := by
  refine ⟨by decide, ?_⟩
  unfold witnessRule both at *
  grind

end Talmud.StandingAtEvidence
