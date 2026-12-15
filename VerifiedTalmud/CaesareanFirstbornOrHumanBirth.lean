import VerifiedTalmud.Catalog
/-! 40a:17–18. The Gemara lists “its mother”, a sacrificial animal, piggul, notar and impurity: five features, one each. Rabbi Shimon, whose derivation this is, is named only in the English. The objection lists ordinary offspring, either sex, not holy from birth and not a gift to the priest: four features. Five against four makes the firstborn list the longer. -/
namespace Talmud.CaesareanFirstbornOrHumanBirth
open Catalog

def paragraph17 : List String := ["אלא", "מבכור", "הוה", "ליה", "למילף", "שכן", "אם", "בהמת", "קדשים", "פגול", "נותר", "וטמא"]
def paragraph18 : List String := ["אדרבה", "מאדם", "הוה", "ליה", "למילף", "שכן", "פשוט", "זכר", "קדוש", "במתנה", "הנך", "נפישן"]

def words : List String := paragraph17 ++ paragraph18
abbrev firstbornLinks (itsMother sacrificial piggul notar impure : Nat) : Nat := itsMother + sacrificial + piggul + notar + impure
abbrev humanLinks (ordinary eitherSex notHoly noGift : Nat) : Nat := ordinary + eitherSex + notHoly + noGift

theorem textualCase (a b c d e : Nat) :
    ((words.drop 5).take 7 = ["שכן", "אם", "בהמת", "קדשים", "פגול", "נותר", "וטמא"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → firstbornLinks a b c d e = 5) := by
  refine ⟨by decide, ?_⟩
  unfold firstbornLinks
  omega

theorem consequence (a b c d : Nat) :
    ((words.drop 17).take 7 = ["שכן", "פשוט", "זכר", "קדוש", "במתנה", "הנך", "נפישן"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → humanLinks a b c d = 4 ∧ humanLinks a b c d < 5) := by
  refine ⟨by decide, ?_⟩
  unfold humanLinks
  omega

end Talmud.CaesareanFirstbornOrHumanBirth
