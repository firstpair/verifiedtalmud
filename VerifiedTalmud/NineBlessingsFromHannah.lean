import VerifiedTalmud.Catalog
/-! 2:2:9. Rebbi Abba of Carthage (the catalog’s rebbi-abba-from-carthage, spelled there קרתגינאה) gives the source. They correspond to the nine mentions of God’s name in Hannah’s prayer. -/
namespace Talmud.NineBlessingsFromHannah
open Catalog

def words : List String := ["תֵּשַׁע", "שֶׁלְרֹאשׁ", "הַשָּׁנָה", "מְנַיִין.", "אָמַר", "רִבִּי", "בָּא", "קַרְתָּיגֵנָא", "כְּנֶגֶד", "תֵּשַׁע", "אַזְכָּרוֹת", "שֶׁכָּתוּב", "בְּפָרָשַׁת", "חַנָּה.", "וְכָתוּב", "בְּסוֹפָהּ", "יי", "יָדִין", "אַפְסֵי", "אָרֶץ."]

abbrev hannahMentions : Nat := 9
abbrev roshHashanahBlessings : Nat := hannahMentions

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-from-carthage» then decide ((words.drop 6).take 2 = ["בָּא", "קַרְתָּיגֵנָא"]) else
  if p = «hannah» then decide ((words.drop 13).take 1 = ["חַנָּה."]) else
  false

theorem textualCase  :
    (inPassage «rebbi-abba-from-carthage» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 0).take 3 = ["תֵּשַׁע", "שֶׁלְרֹאשׁ", "הַשָּׁנָה"]) ∧
    (roshHashanahBlessings = 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-abba-from-carthage» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 8).take 5 = ["כְּנֶגֶד", "תֵּשַׁע", "אַזְכָּרוֹת", "שֶׁכָּתוּב", "בְּפָרָשַׁת"]) ∧
    (roshHashanahBlessings = hannahMentions ∧ hannahMentions = 9) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineBlessingsFromHannah
