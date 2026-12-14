import VerifiedTalmud.Catalog
/-! 2:1:5. Verses are numbered within the Shema section; only the first three need attention. Attention is required up to “You shall repeat” (Deuteronomy 6:7), three verses after the opening verse 6:4. -/
namespace Talmud.ThreeVersesNeedIntent
open Catalog

def words : List String := ["בַּר", "קַפָּרָא", "אָמַר", "אֵין", "לָךְ", "צָרִיךְ", "כַּוָּונָה", "אֶלָּא", "שְׁלֹשָׁה", "פְּסוּקִים", "הָרִאשׁוֹנִים", "בִּלְבַד.", "וְתַנִּי", "כֵן", "וְשִׁנַּנְתָּם", "עַד", "כַּאן", "לְכַוָּונָה", "מִיכַּן", "וָאֵילַךְ", "לְשִׁינּוּן."]

abbrev needsIntent (verse : Nat) : Prop := verse ≤ 3
abbrev firstVerse : Nat := 4
abbrev shinantamVerse : Nat := 7

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 0).take 2 = ["בַּר", "קַפָּרָא"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 3).take 9 = ["אֵין", "לָךְ", "צָרִיךְ", "כַּוָּונָה", "אֶלָּא", "שְׁלֹשָׁה", "פְּסוּקִים", "הָרִאשׁוֹנִים", "בִּלְבַד."]) ∧
    (v = 4 → ¬ needsIntent v) := by
  refine ⟨by decide, ?_⟩
  unfold needsIntent
  omega

theorem consequence (n : Nat) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 14).take 4 = ["וְשִׁנַּנְתָּם", "עַד", "כַּאן", "לְכַוָּונָה"]) ∧
    (n = shinantamVerse - firstVerse → n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold shinantamVerse firstVerse
  omega

end Talmud.ThreeVersesNeedIntent
