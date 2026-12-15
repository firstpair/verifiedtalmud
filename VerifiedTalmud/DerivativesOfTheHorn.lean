import VerifiedTalmud.Catalog
/-! 1:1:4. The first number is the count listed, the second the count that are really fundamental. Six are listed: goring, hitting, biting, wallowing, kicking and pushing. Hitting and goring are fundamental, not derivatives, so of the six only four are derivatives; the answer is that the list starts with the fundamentals. The Jerusalem Talmud’s Rebbi Isaac is entered as rabbi-yitzhak. -/
namespace Talmud.DerivativesOfTheHorn
open Catalog

def words : List String := ["תּוֹלְדוֹת", "הַקֶּרֶן.", "נְגִיחָה", "נְגִיפָה", "נְשִׁיכָה", "רְבִיצָה", "בְעִיטָה", "דְחִיָיה.", "רִבִּי", "יִצְחָק", "מַקְשֵׁי.", "נְגִיפָה", "נְגִיחָה", "עִיקָּר", "הֵן", "וְאַתְּ", "עֲבִיד", "לוֹן", "תּוֹלְדוֹת.", "אֶלָּא", "מַתְחִיל", "בָּעִיקָּר", "וּמְסַיֵים", "בְּתוֹלְדוֹת."]

abbrev derived (listed fundamental : Nat) : Nat := listed - fundamental

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 8).take 2 = ["רִבִּי", "יִצְחָק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 2).take 5 = ["נְגִיחָה", "נְגִיפָה", "נְשִׁיכָה", "רְבִיצָה", "בְעִיטָה"]) ∧
    (derived 6 0 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 11).take 4 = ["נְגִיפָה", "נְגִיחָה", "עִיקָּר", "הֵן"]) ∧
    (derived 6 2 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DerivativesOfTheHorn
