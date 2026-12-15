import VerifiedTalmud.Catalog
/-! 7:2:5. Ḥiyya bar Abba pairs the figure clothed in linen above with the holy linen shirt below. The comparison preserves linen as the material despite the differing descriptions. -/
namespace Talmud.LinenAboveAndBelow
open Catalog

def words : List String := ["וְלַמָּה", "בְבִגְדֵי", "לָבָן.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "בָּא.", "כְּשֵׁירוּת", "שֶׁל", "מַעֲלָן", "כָּךְ", "שֵׁירוּת", "שֶׁל", "מַטָּן.", "מַה", "לְמַעֲלָן", "אִישׁ", "אֶחָד", "בְּתוֹכָם", "לָבוּשׁ", "בַּדִּים.", "אַף", "לְמַטָּן", "כְּתוֹנֶת", "בַּד", "קוֹדֶשׁ", "יִלְבָּשׁ."]

inductive Garment where | linenClothing | linenShirt deriving DecidableEq
abbrev description (above : Bool) := if above then Garment.linenClothing else Garment.linenShirt
abbrev linen : Garment → Bool | .linenClothing => true | .linenShirt => true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 4).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 15).take 7 = ["מַה", "לְמַעֲלָן", "אִישׁ", "אֶחָד", "בְּתוֹכָם", "לָבוּשׁ", "בַּדִּים."] ∧
     (words.drop 22).take 6 = ["אַף", "לְמַטָּן", "כְּתוֹנֶת", "בַּד", "קוֹדֶשׁ", "יִלְבָּשׁ."]) ∧
    (description true = .linenClothing ∧ description false = .linenShirt) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 8).take 7 = ["כְּשֵׁירוּת", "שֶׁל", "מַעֲלָן", "כָּךְ", "שֵׁירוּת", "שֶׁל", "מַטָּן."]) ∧
    (linen (description a) = true ∧ description a ≠ description (!a)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LinenAboveAndBelow
