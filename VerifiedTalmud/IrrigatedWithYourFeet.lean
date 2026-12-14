import VerifiedTalmud.Catalog
/-! 3:3:6. Rebbi Huna gives the reason of the Tanna Rabbi Yehuda (bar Il’ai): “that you irrigated with your feet as in a vegetable garden”. The flags mark irrigation by foot and a vegetable garden. A foot sole is a handbreadth, so a furrow of n soles is n handbreadths. -/
namespace Talmud.IrrigatedWithYourFeet
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "הוּנָא", "טַעֲמָא", "דְּרִבִּי", "יוּדָה", "וְהִשְׁקִיתָ", "בְרַגְלְךָ", "כְּגַן", "הַיָּרָק.", "וְכַמָּה", "הִיא", "שִׁיעוּרָהּ", "שֶׁל", "פַּרְסָה", "טְפַח."]

abbrev gardenFurrow (irrigatedByFoot vegetables : Bool) := irrigatedByFoot && vegetables
abbrev furrowWidth (soles : Nat) : Nat := soles * 1

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "הוּנָא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 3 = ["טַעֲמָא", "דְּרִבִּי", "יוּדָה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 3 = ["וְהִשְׁקִיתָ", "בְרַגְלְךָ", "כְּגַן"]) ∧
    (gardenFurrow true v = v ∧ gardenFurrow false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (n : Nat) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 5 = ["וְכַמָּה", "הִיא", "שִׁיעוּרָהּ", "שֶׁל", "פַּרְסָה"]) ∧
    (furrowWidth 1 = 1 ∧ furrowWidth n = n) := by
  refine ⟨by decide, ?_⟩
  unfold furrowWidth
  omega

end Talmud.IrrigatedWithYourFeet
