import VerifiedTalmud.Catalog
/-! 4:1:6. The flags mark that fire was used and that oil was used. Frying uses both. Fire makes the produce ṭevel anyhow, so frying does as well; and frying without oil is hardly possible. -/
namespace Talmud.FryingInTheField
open Catalog

def words : List String := ["רִבִּי", "יִרְמְיָה", "בָּעֵי", "טִיגְּנוֹ", "בַשָּׂדֶה", "מַהוּ", "בְּלֹא", "כָּךְ", "אֵין", "הָאוֹר", "טוֹבֵל.", "אִילּוּ", "אֵיפְשַׁר", "דְּלֹא", "מִיתַּן", "גַּבֵּיהּ", "מְשַׁח."]

abbrev tevel (fire oil : Bool) : Bool := fire || oil

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 1 = ["יִרְמְיָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 3 = ["טִיגְּנוֹ", "בַשָּׂדֶה", "מַהוּ"]) ∧
    (tevel true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 6).take 4 = ["בְּלֹא", "כָּךְ", "אֵין", "הָאוֹר"]) ∧
    (tevel true o = true ∧ tevel false false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.FryingInTheField
