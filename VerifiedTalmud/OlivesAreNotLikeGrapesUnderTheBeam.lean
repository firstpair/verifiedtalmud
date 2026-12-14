import VerifiedTalmud.Catalog
/-! 3:2:9. Rebbi Yose ben Rebbi Jehudah allows it; the first flag selects his view, the second marks olives rather than grapes. Grapes are soft and release their wine when trodden; olives are hard and do not release oil. The first flag marks soft fruit, the second treading. -/
namespace Talmud.OlivesAreNotLikeGrapesUnderTheBeam
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "יוּדָה", "אוֹמֵר", "אִם", "רָצָה", "מֵבִיא", "זֵתִים", "וְנוֹתְנָן", "תַּחַת", "הַמָּמָל", "וְהוֹלֵךְ", "וּבָא", "עֲלֵיהֶן.", "אָמְרוּ", "לוֹ", "לֹא", "דוֹמִין", "זֵיתִים", "לָעֲנָבִים.", "עֲנָבִים", "דִּיהוֹת", "וְנוֹתְקוֹת", "אֶת", "הַיַּיִן", "זֵיתִין", "קָשִׁין", "וְאֵינָן", "נוֹתְקִין", "אֶת", "הַשֶּׁמֶן."]

abbrev mayTread (yoseView olives : Bool) := yoseView || !olives
abbrev releasesLiquid (soft trodden : Bool) := soft && trodden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 1).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "יוּדָה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 7).take 7 = ["אִם", "רָצָה", "מֵבִיא", "זֵתִים", "וְנוֹתְנָן", "תַּחַת", "הַמָּמָל"]) ∧
    (mayTread true o = true ∧ mayTread false true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 28).take 6 = ["זֵיתִין", "קָשִׁין", "וְאֵינָן", "נוֹתְקִין", "אֶת", "הַשֶּׁמֶן."]) ∧
    (releasesLiquid false t = false ∧ releasesLiquid true true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.OlivesAreNotLikeGrapesUnderTheBeam
