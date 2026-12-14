import VerifiedTalmud.Catalog
/-! 7:1:2. The first flag marks a local custom, the second that it differs from the halakha. Where custom differs, custom prevails. Rav Hoshaia (רב הושעיה) is not named: the catalog places that spelling under rabbi-oshaya, but in the Jerusalem Talmud it may be the later Rav Hoshaia. The first flag marks this case, the second the claimant. Rebbi Immi says the claimant proves his claim everywhere except here. -/
namespace Talmud.CustomOverridesAndTheBurdenOfProof
open Catalog

def words : List String := ["הלכה:", "הַשּׂוֹכֵר", "אֶת", "הַפּוֹעֲלִין", "כול׳.", "אָמַר", "רַב", "הוֹשַׁעְיָה.", "זֹאת", "אוֹמֶרֶת.", "הַמִּנְהַג", "מְבַטֵּל", "אֶת", "הַהֲלָכָה.", "אָמַר", "רִבִּי", "אִימִּי.", "כָּל", "הַמּוֹצִיא", "מֵחֲבֵירוֹ", "עָלָיו", "לְהָבִיא", "רְאָיָיה", "חוּץ", "מִזּוֹ."]

abbrev followsHalakha (customExists differs : Bool) := !customExists || !differs
abbrev claimantProves (thisCase isClaimant : Bool) := isClaimant && !thisCase

def inPassage (p : Person) : Bool :=
  if p = «rebbi-immi» then decide ((words.drop 14).take 3 = ["אָמַר", "רִבִּי", "אִימִּי."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-immi» = true ∧
     (words.drop 10).take 4 = ["הַמִּנְהַג", "מְבַטֵּל", "אֶת", "הַהֲלָכָה."]) ∧
    (followsHalakha true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rebbi-immi» = true ∧
     (words.drop 17).take 8 = ["כָּל", "הַמּוֹצִיא", "מֵחֲבֵירוֹ", "עָלָיו", "לְהָבִיא", "רְאָיָיה", "חוּץ", "מִזּוֹ."]) ∧
    (claimantProves true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CustomOverridesAndTheBurdenOfProof
