import VerifiedTalmud.Catalog
/-! 6:2:4. The flag says whether the victim is the Sanctuary. “To his neighbor.” -/
namespace Talmud.NoDoubleToTheSanctuary
open Catalog

def words : List String := ["שֶׁאֵין", "בּוֹ", "בְּהֶקְדֵּשׁ", "תַּשְׁלוּמֵי", "כֶפֶל.", "שֶׁנֶּאֱמַר", "יְשַׁלֵּם", "שְׁנַיִם", "לְרֵעֵהוּ", "וְלֹא", "לְהֶקְדֵּשׁ."]

abbrev double3148 (sanctuary : Bool) : Bool := !sanctuary

theorem textualCase  :
    ((words.drop 0).take 5 = ["שֶׁאֵין", "בּוֹ", "בְּהֶקְדֵּשׁ", "תַּשְׁלוּמֵי", "כֶפֶל."]) ∧
    (double3148 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["שֶׁנֶּאֱמַר", "יְשַׁלֵּם", "שְׁנַיִם", "לְרֵעֵהוּ", "וְלֹא", "לְהֶקְדֵּשׁ."]) ∧
    (double3148 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoDoubleToTheSanctuary
