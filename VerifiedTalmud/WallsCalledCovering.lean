import VerifiedTalmud.Catalog
/-! 1:6:4. The flags record material that receives impurity and that it serves as a wall. A wall is also called covering. Yes; only the covering proper must be of material that does not. Rebbi Yasa is taken as Rabbi Assi, by the Jerusalem Talmud spelling. -/
namespace Talmud.WallsCalledCovering
open Catalog

def words : List String := ["רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "חָמָא", "בַּר", "חֲנִינָה.", "וְסַכּוֹתָ", "עַל", "הָאָרֹן", "אֶת", "הַכַּפּוֹרֶת.", "מִיכָּן", "שֶׁהַדּוֹפָן", "קָרוּי", "סְכָךְ.", "מִיכָּן", "שֶׁעוֹשִׂין", "דְּפָנוֹת", "בְּדָבָר", "שֶׁהוּא", "מְקַבֵּל", "טוּמְאָה."]

abbrev validWall (receivesImpurity isWall : Bool) := isWall || !receivesImpurity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 0).take 3 = ["רִבִּי", "יָסָא", "בְשֵׁם"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 3).take 4 = ["רִבִּי", "חָמָא", "בַּר", "חֲנִינָה."]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 12).take 3 = ["מִיכָּן", "שֶׁהַדּוֹפָן", "קָרוּי"]) ∧
    (validWall r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 16).take 6 = ["מִיכָּן", "שֶׁעוֹשִׂין", "דְּפָנוֹת", "בְּדָבָר", "שֶׁהוּא", "מְקַבֵּל"]) ∧
    (validWall true true = true ∧ validWall true false = false ∧ validWall x false = !x) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.WallsCalledCovering
