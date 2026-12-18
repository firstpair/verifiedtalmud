import VerifiedTalmud.Catalog
/-! 2:4:7. Use the three additions listed here. Assume lawful access and valid matzah, including the required redemption of second tithe where applicable. Include priests among Israel for that case. Compare a priest with a non-priest under the same assumptions about the bread. The three examples do not exhaust the eligible sources of matzah. -/
namespace Talmud.PassoverBreadFromSacredShares
open Catalog

def words : List String := ["מְנַיִין", "שֶׁהַכֹּהֲנִים", "יוֹצְאִין", "יְדֵי", "חוֹבָתָן", "בַּחַלָּה", "וּבַתְּרוּמָה", "וְיִשְׂרָאֵל", "בְּמַעֲשֵׂר", "שֵׂינִי", "בַפֶּסַח.", "תַּלְמוּד", "לוֹמַר", "תֹּאכְלוּ", "מַצּוֹת.", "רִיבָה."]

inductive Bread1806 where | hallah | terumah | secondTithe deriving DecidableEq
abbrev eligible1806 (priest : Bool) : Bread1806 → Bool | .secondTithe => true | _ => priest

theorem textualCase (b : Bread1806) :
    ((words.drop 0).take 11 = ["מְנַיִין", "שֶׁהַכֹּהֲנִים", "יוֹצְאִין", "יְדֵי", "חוֹבָתָן", "בַּחַלָּה", "וּבַתְּרוּמָה", "וְיִשְׂרָאֵל", "בְּמַעֲשֵׂר", "שֵׂינִי", "בַפֶּסַח."] ∧
     (words.drop 11).take 5 = ["תַּלְמוּד", "לוֹמַר", "תֹּאכְלוּ", "מַצּוֹת.", "רִיבָה."]) ∧
    (eligible1806 false b = true ↔ b = .secondTithe) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bread1806) :
    ((words.drop 1).take 6 = ["שֶׁהַכֹּהֲנִים", "יוֹצְאִין", "יְדֵי", "חוֹבָתָן", "בַּחַלָּה", "וּבַתְּרוּמָה"] ∧
     (words.drop 11).take 5 = ["תַּלְמוּד", "לוֹמַר", "תֹּאכְלוּ", "מַצּוֹת.", "רִיבָה."]) ∧
    (eligible1806 true b ≠ eligible1806 false b ↔ b = .hallah ∨ b = .terumah) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PassoverBreadFromSacredShares
