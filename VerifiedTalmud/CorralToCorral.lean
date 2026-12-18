import VerifiedTalmud.Catalog
/-! 3:3:4. Gap measured against a corral’s length. Milk and shear. -/
namespace Talmud.CorralToCorral
open Catalog

def words : List String := ["וּבִלְבַד", "שֶלֹּא", "יְהֶא", "בֵּין", "סַהַר", "לְסַהַר", "כִּמְלוֹא", "סַהַר.", "אוֹתוֹ", "הַמָּקוֹם", "חוֹלֵב", "בּוֹ.", "וְגּוֹזֵז", "בּוֹ", "וּמוֹלִיךְ", "וּמֵבִיא", "אֶת", "הַצֹּאן", "דֶּרֶךְ", "עָלֶיהָ."]

abbrev allowed2825 (gap corral : Nat) : Bool := gap < corral

theorem textualCase  :
    ((words.drop 0).take 8 = ["וּבִלְבַד", "שֶלֹּא", "יְהֶא", "בֵּין", "סַהַר", "לְסַהַר", "כִּמְלוֹא", "סַהַר."]) ∧
    (allowed2825 3 4 = true ∧ allowed2825 4 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["אוֹתוֹ", "הַמָּקוֹם", "חוֹלֵב", "בּוֹ."]) ∧
    (allowed2825 1 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CorralToCorral
