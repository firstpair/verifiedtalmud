import VerifiedTalmud.Catalog
/-! 2:2:4. Remove the introductory verb and geographical term to isolate Machaerus and Gadara. Count from the first word after the attribution. Retain the bracketed reading in the final four words. -/
namespace Talmud.TheViewFromBetBiltin
open Catalog

def words : List String := ["תַּנֵּי.", "בְּהָרֵי", "מְכָוָור", "וְגָדוֹר.", "אָמַר", "רַב", "חוּנָה.", "כַּד", "סַלְקִינָן", "לְהָכָא", "סָ‍לְקִינָן", "לְרֹאשׁ", "בֵּית", "בִּלְתִּין", "וַהֲוִינָן", "חַמְיָין", "[דִּקְלַיָיא", "דְ]בָבֶל", "כְּאִילֵּין", "חָגַיָיא."]

abbrev mountainList := words.take 4
abbrev observation := words.drop 7

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 5).take 2 = ["רַב", "חוּנָה."]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 4 = ["תַּנֵּי.", "בְּהָרֵי", "מְכָוָור", "וְגָדוֹר."]) ∧
    (mountainList.drop 2 = ["מְכָוָור", "וְגָדוֹר."]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 4).take 3 = ["אָמַר", "רַב", "חוּנָה."] ∧
     (words.drop 11).take 3 = ["לְרֹאשׁ", "בֵּית", "בִּלְתִּין"] ∧
     (words.drop 16).take 4 = ["[דִּקְלַיָיא", "דְ]בָבֶל", "כְּאִילֵּין", "חָגַיָיא."]) ∧
    ((observation.drop 4).take 3 = ["לְרֹאשׁ", "בֵּית", "בִּלְתִּין"] ∧ observation.drop 9 = ["[דִּקְלַיָיא", "דְ]בָבֶל", "כְּאִילֵּין", "חָגַיָיא."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheViewFromBetBiltin
