import VerifiedTalmud.Catalog
/-! 6:1:4. The first pays in produce and the second in money. The flag marks payment in kind. For a crop in multiples of twelve the halves, thirds and quarters are exact. Each group of twelve yields six, four or three units respectively. -/
namespace Talmud.ThreeFormsOfFieldTenure
open Catalog

def words : List String := ["הַחוֹכֵר", "בְּפֵירוֹת", "הַשּׂוֹכֵר", "בְּמָעוֹת", "הַמְקַבֵּל", "לְמֶחֱצָה", "לִשְׁלִישׁ", "וְלִרְבִיעַ."]

abbrev rent (inKind : Bool) := if inKind then "produce" else "money"
abbrev portions (crop : Nat) := [crop/2,crop/3,crop/4]

theorem textualCase  :
    ((words.drop 0).take 4 = ["הַחוֹכֵר", "בְּפֵירוֹת", "הַשּׂוֹכֵר", "בְּמָעוֹת"]) ∧
    (rent true = "produce" ∧ rent false = "money") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 4).take 4 = ["הַמְקַבֵּל", "לְמֶחֱצָה", "לִשְׁלִישׁ", "וְלִרְבִיעַ."]) ∧
    (portions (12*n) = [6*n,4*n,3*n]) := by
  refine ⟨by decide, ?_⟩
  simp [portions]; omega

end Talmud.ThreeFormsOfFieldTenure
