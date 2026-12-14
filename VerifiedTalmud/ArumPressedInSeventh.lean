import VerifiedTalmud.Catalog
/-! 5:2:7. The flag records whether pressing the leaves counts as uprooting. The stages are planting, growth to an egg’s size, pressing and uprooting; only planting falls before the year. -/
namespace Talmud.ArumPressedInSeventh
open Catalog

def words : List String := ["רִבִּי", "חִזְקִיָּה", "פָּתַר", "מַתְנִיתָא", "עֶרֶב", "רֹאשׁ", "הַשָּׁנָה", "שְּׁבִיעִית.", "נָטְעוּ", "עֶרֶב", "רֹאשׁ", "הַשָּׁנָה", "שְּׁבִיעִית", "וְעָשָׂה", "בֵּיצָה", "בִּתְחִילַּת", "שְׁבִיעִית", "וְדִיכְּנוֹ", "בַּשְּׁבִיעִית", "וְעָקְרוֹ", "בְסוֹף", "שְּׁבִיעִית.", "אִין", "תֵּימַר", "דִּיכּוּן", "כְּעִיקּוּר", "כּוּלּוֹ", "לְבַעַל", "הַבַּיִת.", "אִין", "תֵּימַר", "אֵין", "דִּיכּוּן", "כְּעִיקּוּר", "אֵין", "כּוּלּוֹ", "לְבַעַל", "הַבַּיִת", "לְפִיכָךְ", "אֵין", "לָעֲנִיִים", "עִמּוֹ", "חֶשְׁבּוֹן."]

abbrev allToOwner (pressingIsUprooting : Bool) := pressingIsUprooting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((words.drop 0).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 22).take 6 = ["אִין", "תֵּימַר", "דִּיכּוּן", "כְּעִיקּוּר", "כּוּלּוֹ", "לְבַעַל"]) ∧
    (allToOwner d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (stages : Nat) :
    (inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 19).take 2 = ["וְעָקְרוֹ", "בְסוֹף"]) ∧
    (stages = 4 → stages - 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ArumPressedInSeventh
