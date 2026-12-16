import VerifiedTalmud.Catalog
/-! 4:8:10. Follow the school’s reading of the written condition. None leaves a claim by other grounds undecided. The stated amount is preserved even when zero. The first flag selects the House of Hillel after its reversal or the House of Shammai. These are collective rulings. -/
namespace Talmud.InterpretingTheRemarriageClause
open Catalog

def words : List String := ["בֵּית", "שַׁמַּי", "עָבְדִין", "כְּתוּבָּה", "מִדְרָשׁ.", "דְּבֵית", "שַׁמַּי", "דָרְשֵׁי.", "בְּסֶפֶר", "כְּתוּבָּה", "מְלַמֵּד.", "שֶׁהוּא", "כוֹתֵב", "לָהּ.", "שֶׁאִם", "תִּינָּשְׂאִי", "לְאַחֵר", "תִּיטְּלִי", "מַה", "שֶׁכָּתוּב", "לֵיכִי.", "חָזְרוּ", "בֵית", "הִלֵּל", "לְהוֹרוֹת", "כְּדִבְרֵי", "בֵית", "שַׁמַּי."]

def due1070 (eligible : Bool) (written : Nat) := if eligible then some written else none
abbrev final1070 (_hillel eligible : Bool) (written : Nat) := due1070 eligible written

theorem textualCase (n : Nat) :
    ((words.drop 0).take 5 = ["בֵּית", "שַׁמַּי", "עָבְדִין", "כְּתוּבָּה", "מִדְרָשׁ."] ∧
     (words.drop 14).take 7 = ["שֶׁאִם", "תִּינָּשְׂאִי", "לְאַחֵר", "תִּיטְּלִי", "מַה", "שֶׁכָּתוּב", "לֵיכִי."]) ∧
    (due1070 true n = some n ∧ due1070 false n ≠ some n) := by
  refine ⟨by decide, ?_⟩
  simp [due1070]

theorem consequence (e : Bool) (n : Nat) :
    ((words.drop 21).take 7 = ["חָזְרוּ", "בֵית", "הִלֵּל", "לְהוֹרוֹת", "כְּדִבְרֵי", "בֵית", "שַׁמַּי."]) ∧
    (final1070 true e n = final1070 false e n) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.InterpretingTheRemarriageClause
