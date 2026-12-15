import VerifiedTalmud.Catalog
/-! 8:2:8. Because of the first, pork was eaten; because of the second, a woman had to leave her house. Some say three persons were killed over it. -/
namespace Talmud.ThreeKilledOverTheDecree
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "עַל", "הָרִאשׁוֹנִים", "נֶאֱכַל", "בְּשַׂר", "חֲזִיר.", "עַל", "הַשְּׁנִיִּים", "יָצְאָה", "אִשָּׁה", "מִבֵּיתָהּ.", "וְיֵשׁ", "אוֹמְרִים", "שֶׁנֶּהֶרְגּוּ", "עָלֶיהָ", "שְׁלֹשָׁה", "נְפָשׁוֹת."]

abbrev outcome (group : Nat) : String := if group = 1 then "pork eaten" else "woman left her house"
abbrev killed (someSay : Bool) : Nat := if someSay then 3 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 1).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yaakov-b-idi» = true ∧
     (words.drop 5).take 4 = ["עַל", "הָרִאשׁוֹנִים", "נֶאֱכַל", "בְּשַׂר"]) ∧
    (outcome 1 = "pork eaten" ∧ outcome 2 = "woman left her house") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yaakov-b-idi» = true ∧
     (words.drop 17).take 3 = ["שֶׁנֶּהֶרְגּוּ", "עָלֶיהָ", "שְׁלֹשָׁה"]) ∧
    (killed true = 3 ∧ killed false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeKilledOverTheDecree
