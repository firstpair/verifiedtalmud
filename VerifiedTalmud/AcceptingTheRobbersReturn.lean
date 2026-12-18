import VerifiedTalmud.Catalog
/-! 10:4:3. The first flag says whether the robber repented and offers to return what he took, the second whether the victim accepts it. Only acceptance displeases them. -/
namespace Talmud.AcceptingTheRobbersReturn
open Catalog

def words : List String := ["הַגּוֹזֵל", "שֶׁעָשָׂה", "תְשׁוּבָה", "וּבִיקֵּשׁ", "לְהַחֲזִיר", "אֶת", "הַגְּזֵילָה", "הַמְּקַבֵּל", "הִימֶּנּוּ", "אֵין", "רוּחַ", "חֲכָמִים", "נוֹחָה", "הִימֶּינּוּ."]

abbrev sagesPleased2202 (repentantReturns accepts : Bool) := !(repentantReturns && accepts)

theorem textualCase (r a : Bool) :
    ((words.drop 7).take 7 = ["הַמְּקַבֵּל", "הִימֶּנּוּ", "אֵין", "רוּחַ", "חֲכָמִים", "נוֹחָה", "הִימֶּינּוּ."]) ∧
    (sagesPleased2202 r a = false ↔ r = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem consequence  :
    ((words.drop 0).take 7 = ["הַגּוֹזֵל", "שֶׁעָשָׂה", "תְשׁוּבָה", "וּבִיקֵּשׁ", "לְהַחֲזִיר", "אֶת", "הַגְּזֵילָה"]) ∧
    (sagesPleased2202 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AcceptingTheRobbersReturn
