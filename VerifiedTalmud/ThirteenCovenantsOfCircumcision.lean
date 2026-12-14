import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3:9:2. The passage runs from the covenant with Abram to “My covenant I shall affirm with Isaac”. Thirteen; the second claim checks the count against twelve and thirteen. -/
namespace Talmud.ThirteenCovenantsOfCircumcision
open Catalog

def words : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹחָנָן", "בַּר", "מַרְיָיה.", "כְּתִיב", "בַּיּוֹם", "הַהוּא", "כָּרַת", "יי", "בְּרִית", "אֵֶת", "אַבְרָם", "לֵאמוֹר", "וגו׳", "עַד", "וְאֶת", "בְּרִיתִי", "אָקִים", "אֶת", "יִצְחָק", "וגו״", "שְׁלֹשׁ", "עֶשְׂרֵה", "בְּרִיתוֹת."]

abbrev covenantPartner (p : Person) : Bool := p = «abraham» || p = «isaac»
abbrev covenants : Nat := 13
abbrev fewer (n : Nat) : Bool := decide (n < covenants)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-marya» then decide ((words.drop 1).take 5 = ["אָמַר", "רִבִּי", "יוֹחָנָן", "בַּר", "מַרְיָיה."]) else
  if p = «abraham» then decide ((words.drop 11).take 3 = ["בְּרִית", "אֵֶת", "אַבְרָם"]) else
  if p = «isaac» then decide ((words.drop 20).take 2 = ["אֶת", "יִצְחָק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yohanan-b-marya» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 6).take 9 = ["כְּתִיב", "בַּיּוֹם", "הַהוּא", "כָּרַת", "יי", "בְּרִית", "אֵֶת", "אַבְרָם", "לֵאמוֹר"]) ∧
    (covenantPartner «abraham» = true ∧ covenantPartner «isaac» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yohanan-b-marya» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 23).take 3 = ["שְׁלֹשׁ", "עֶשְׂרֵה", "בְּרִיתוֹת."]) ∧
    (fewer 12 = true ∧ fewer 13 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirteenCovenantsOfCircumcision
