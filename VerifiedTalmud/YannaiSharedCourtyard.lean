import VerifiedTalmud.Catalog
/-! 5:1:4. In the qualification of Rabbi Yoḥanan’s report from Rabbi Yannai, a direction to pile does no work for goods already heaped. The modeled transfer then depends on movement. The old and new pile cases differ exactly when a direction to pile is given without a further act of movement. -/
namespace Talmud.YannaiSharedCourtyard
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יַנַּאי.", "הַשּׁוּתָפִין", "קוֹנִין", "זֶה", "מִזֶּה", "בְחָצֵר", "וְחַיָיבִין", "זֶה", "בְנִיזְקֵי", "זֶה.", "אָמַר", "רִבִּי", "בּוּן", "בַּר", "כַּהֲנָא.", "בְּאוֹמֵר.", "צְבוֹר", "וְאַקְנֶה.", "אֲבָל", "אִם", "צְבוּרִין", "לֹא", "קָנָה", "עַד", "שֶׁיְּטַלְטֵל."]

def acquired (priorPile directed moved : Bool) := moved || (!priorPile && directed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 3).take 2 = ["רִבִּי", "יַנַּאי."]) else
  false

theorem textualCase (d m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 5).take 5 = ["הַשּׁוּתָפִין", "קוֹנִין", "זֶה", "מִזֶּה", "בְחָצֵר"] ∧
     (words.drop 20).take 9 = ["צְבוֹר", "וְאַקְנֶה.", "אֲבָל", "אִם", "צְבוּרִין", "לֹא", "קָנָה", "עַד", "שֶׁיְּטַלְטֵל."]) ∧
    (acquired true d m = m) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence (d m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 19).take 10 = ["בְּאוֹמֵר.", "צְבוֹר", "וְאַקְנֶה.", "אֲבָל", "אִם", "צְבוּרִין", "לֹא", "קָנָה", "עַד", "שֶׁיְּטַלְטֵל."]) ∧
    (acquired true d m ≠ acquired false d m ↔ d = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

end Talmud.YannaiSharedCourtyard
