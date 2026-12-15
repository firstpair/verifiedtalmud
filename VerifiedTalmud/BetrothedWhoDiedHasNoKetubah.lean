import VerifiedTalmud.Catalog
/-! 4:4:3. The flags mark that she was only betrothed and that she died. Then there is no ketubah. Rebbi Ze‘ira is the catalog’s Rabbi Zeira (rav-zera); Rav Hamnuna, in whose name he speaks, is left unnamed because the catalog cannot yet tell its two Rav Hamnunas apart. The flags mark that the end of the marriage freed her to marry others and that she was betrothed. A divorce frees her; her death does not, so it is not treated as divorce with a ketubah. -/
namespace Talmud.BetrothedWhoDiedHasNoKetubah
open Catalog

def words : List String := ["רִבִּי", "זְעוּרָא", "בְשֵׁם", "רִבִּי", "הַמְנוּנָא", "אָמַר.", "אֲרוּסָה", "שֶׁמֵּתָה", "אֵין", "לָהּ", "כְּתוּבָּה.", "שֶׁלֹֹּא", "הוּתְּרָה", "לְהִינָּשֵׂא", "לַשּׁוּק.", "שֶׁלֹּא", "תֹאמַר.", "יֵעָשֶׂה", "כְמִי", "שֶׁגֵּירַשּׁ", "וִיהֵא", "לֵיהּ", "כְּתוּבָּה.", "לְפוּם", "כֵּן", "צָרִיךְ", "מֵימַר", "אֵין", "לָהּ", "כְּתוּבָּה."]

abbrev ketubahDue (betrothedOnly died : Bool) : Bool := !(betrothedOnly && died)
abbrev likeDivorced (freedToMarryOthers betrothed : Bool) : Bool := freedToMarryOthers && betrothed

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רִבִּי", "זְעוּרָא"]) else
  false

theorem textualCase (b d : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 6).take 5 = ["אֲרוּסָה", "שֶׁמֵּתָה", "אֵין", "לָהּ", "כְּתוּבָּה."]) ∧
    (ketubahDue b d = false ↔ b = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (f b : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 11).take 4 = ["שֶׁלֹֹּא", "הוּתְּרָה", "לְהִינָּשֵׂא", "לַשּׁוּק."]) ∧
    (likeDivorced f b = true ↔ f = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

end Talmud.BetrothedWhoDiedHasNoKetubah
