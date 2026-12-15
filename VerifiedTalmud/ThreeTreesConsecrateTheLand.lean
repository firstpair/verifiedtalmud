import VerifiedTalmud.Catalog
/-! 72a:1. The Gemara asks whether Rabbi Shimon (taken to be Rabbi Shimon bar Yoḥai) can follow Rabbi Akiva, from this baraita. Consecrating three trees planted ten to a beit se’a consecrates the land and the trees between them; fewer trees do not. The redemption is at the Torah’s rate of fifty silver shekels for an area sown with a ḥomer of barley. -/
namespace Talmud.ThreeTreesConsecrateTheLand
open Catalog

def words : List String := ["ומי", "מצית", "מוקמת", "לה", "לר'", "שמעון", "כר'", "עקיבא", "והא", "תניא", "הקדיש", "שלשה", "אילנות", "ממטע", "עשרה", "לבית", "סאה", "הרי", "הקדיש", "את", "הקרקע", "ואת", "האילנות", "שביניהם", "לפיכך", "כשהוא", "פודה", "פודה", "בית", "זרע", "חומר", "שעורים", "בחמשים", "שקל", "כסף"]

abbrev landIncluded (trees : Nat) (densityTenPerSeah : Bool) : Bool := 3 ≤ trees && densityTenPerSeah
abbrev redemptionPrice (homers : Nat) : Nat := 50 * homers

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 2 = ["לר'", "שמעון"]) else
  if p = «rabbi-akiva» then decide ((words.drop 6).take 2 = ["כר'", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 11 = ["הקדיש", "שלשה", "אילנות", "ממטע", "עשרה", "לבית", "סאה", "הרי", "הקדיש", "את", "הקרקע"]) ∧
    (landIncluded 3 true = true ∧ landIncluded 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 27).take 8 = ["פודה", "בית", "זרע", "חומר", "שעורים", "בחמשים", "שקל", "כסף"]) ∧
    (redemptionPrice 1 = 50 ∧ redemptionPrice 3 = 150) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeTreesConsecrateTheLand
