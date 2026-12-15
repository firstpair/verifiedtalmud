import VerifiedTalmud.Catalog
/-! 1:2:2. The Mishnah: whipping by three judges; the flag says the case is treated as capital. He may die from the whipping, so the case has a capital side, which would call for twenty more judges. -/
namespace Talmud.WhippingByThreeOrTwentyThree
open Catalog

def words : List String := ["הלכה:", "מַכּוֹת", "בִּשְׁלשָׁה", "כול׳.", "רִבִּי", "אַבָּהוּ", "בָעֵי.", "מַכּוֹת", "בְּעֶשְׂרִים", "וּשְׁלשָׁה.", "פְּעָמִים", "שֶׁמֵּת", "מִמַּכּוֹתָיו", "וַהֲרֵי", "יֵשׁ", "בּוֹ", "דִינֵי", "נְפָשׁוֹת."]

abbrev judges (mayKill : Bool) : Nat := if mayKill then 23 else 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 4).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 1).take 2 = ["מַכּוֹת", "בִּשְׁלשָׁה"]) ∧
    (judges false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 10).take 7 = ["פְּעָמִים", "שֶׁמֵּת", "מִמַּכּוֹתָיו", "וַהֲרֵי", "יֵשׁ", "בּוֹ", "דִינֵי"]) ∧
    (judges true - judges false = 20 ∧ judges true = 23) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhippingByThreeOrTwentyThree
