import VerifiedTalmud.Catalog
/-! 11:4:11. Use none for the unstated tenth round without water. The first and second are expressly contrasted. Read even the tenth as including the earlier sampled rounds. Compare positive entries in the record. Silence does not establish purity. -/
namespace Talmud.FirstSecondAndTenthInTheClayVessel
open Catalog

def words : List String := ["חַרְסָן", "שֶׁל", "זָב", "רִאשׁוֹן", "טָמֵא", "וְשֵׁנִי", "טָהוֹר.", "בְּמַה", "דְבָרִים", "אֲמוּרִים", "שֶׁלֹּא", "נָתַן", "לְתוֹכָן", "מַיִם.", "אֲבָל", "נָתַן", "לְתוֹכָן", "מַיִם", "אֲפִילוּ", "עֲשִׂירִי", "טָמֵא."]

inductive Sample1841 where | first | second | tenth deriving DecidableEq
abbrev recorded1841 (water : Bool) (n : Sample1841) : Option Bool := if water then some true else match n with | .first => some true | .second => some false | .tenth => none

theorem textualCase (n : Sample1841) :
    ((words.drop 0).take 7 = ["חַרְסָן", "שֶׁל", "זָב", "רִאשׁוֹן", "טָמֵא", "וְשֵׁנִי", "טָהוֹר."] ∧
     (words.drop 7).take 7 = ["בְּמַה", "דְבָרִים", "אֲמוּרִים", "שֶׁלֹּא", "נָתַן", "לְתוֹכָן", "מַיִם."]) ∧
    (recorded1841 false n = some false ↔ n = .second) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Sample1841) :
    ((words.drop 14).take 7 = ["אֲבָל", "נָתַן", "לְתוֹכָן", "מַיִם", "אֲפִילוּ", "עֲשִׂירִי", "טָמֵא."]) ∧
    ((∀ w, recorded1841 w n = some true ↔ w = true) ↔ n = .second ∨ n = .tenth) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FirstSecondAndTenthInTheClayVessel
