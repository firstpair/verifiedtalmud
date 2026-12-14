import VerifiedTalmud.Catalog
/-! 2:1:15. The first flag says the occasion is a mitzva such as the intercalation, the second that one hastens. Rabbis come early to the intercalation. It is a mitzva to come early so as to be quick in commandments; without hastening there is no merit of earliness. Rav Naḥman and Rebbi Mana are left unnamed: this late Jerusalem Rav Naḥman is not identified in the catalog and the two Rebbi Mana entries are identical. -/
namespace Talmud.HasteningToTheIntercalation
open Catalog

def words : List String := ["וְכֵן", "חַמְיָין", "רַבָּנִן", "מְקַדְּמִין", "לְעִיבּוּרָה.", "רַב", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "מָנָא.", "מִצְוָה", "לְהַקְדִּים", "כְּדֵי", "לְזָרֵז", "בַּמִּצְוֹת."]

abbrev early (intercalation hasten : Bool) : Bool := intercalation && hasten

theorem textualCase (x : Bool) :
    ((words.drop 0).take 5 = ["וְכֵן", "חַמְיָין", "רַבָּנִן", "מְקַדְּמִין", "לְעִיבּוּרָה."]) ∧
    (early true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (i : Bool) :
    ((words.drop 10).take 4 = ["מִצְוָה", "לְהַקְדִּים", "כְּדֵי", "לְזָרֵז"]) ∧
    (early i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.HasteningToTheIntercalation
