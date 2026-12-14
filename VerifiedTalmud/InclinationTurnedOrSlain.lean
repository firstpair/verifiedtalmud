import VerifiedTalmud.Catalog
/-! 5:5:5. The flags record that the inclination remains alive and that it was turned. Abraham is the case with both true. David killed it, so the first flag is false. -/
namespace Talmud.InclinationTurnedOrSlain
open Catalog

def words : List String := ["אַבְרָהָם", "עָשָׂה", "יֵצֶר", "רַע", "טוֹב.", "וּמַה", "טַעֲמָא.", "וּמָצָאתָ", "אֶת", "לְבָבוֹ", "נֶאֱמָן", "לְפָנֶיךָ.", "אָמַר", "רִבִּי", "אָחָא", "וְהִפְשִׁיר", "עִמּוֹ", "וְכָרוֹת", "עִמּוֹ", "הַבְּרִית.", "אֲבָל", "דָּוִד", "לֹא", "הָיָה", "יָכוֹל", "בּוֹ", "וְהָרְגוֹ", "בִלְבָבוֹ.", "מַה", "טַעֲמָא", "וְלִיבִּי", "חָלַל", "בְּקִרְבִּי."]

abbrev turnedGood (alive turned : Bool) := alive && turned

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 0).take 5 = ["אַבְרָהָם", "עָשָׂה", "יֵצֶר", "רַע", "טוֹב."]) else
  if p = «king-david» then decide ((words.drop 20).take 2 = ["אֲבָל", "דָּוִד"]) else
  false

theorem textualCase (a t : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 0).take 5 = ["אַבְרָהָם", "עָשָׂה", "יֵצֶר", "רַע", "טוֹב."]) ∧
    (turnedGood a t = true ↔ a = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

theorem consequence (t a : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 20).take 8 = ["אֲבָל", "דָּוִד", "לֹא", "הָיָה", "יָכוֹל", "בּוֹ", "וְהָרְגוֹ", "בִלְבָבוֹ."]) ∧
    (turnedGood false t = false ∧ (turnedGood a false = false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

end Talmud.InclinationTurnedOrSlain
