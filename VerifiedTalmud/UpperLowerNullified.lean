import VerifiedTalmud.Catalog
/-! 3:5:6. The flags record whether the upper and the lower portions are nullified. The goal restates the first horn. The dilemma is raised against Rabbi Zeira from the statement of Rabbi Bun bar Ḥiyya. -/
namespace Talmud.UpperLowerNullified
open Catalog

def words : List String := ["וְלֵית", "הָדָא", "דְּרִבִּי", "בּוּן", "בַּר", "חִיָיה", "תְּתִיבָה", "עַל", "דְּרִבִּי", "זְעִירָא.", "מָה", "נַפְשָׁךְ", "אִם", "שֶׁלְּמַעֲלָן", "בָּטֵל", "אַף", "שֶׁלְּמַטָּן", "בָּטֵל.", "אִם", "שֶׁלְּמַטָּן", "לֹא", "בָטֵל", "אַף", "שֶׁלְּמַעֲלָן", "לֹא", "בָטֵל", "שֶׁכְּבָר", "קִידֵּשׁ."]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 3).take 3 = ["בּוּן", "בַּר", "חִיָיה"]) else
  if p = «rav-zera» then decide ((words.drop 9).take 1 = ["זְעִירָא."]) else
  false

theorem textualCase (u l : Bool) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 12).take 6 = ["אִם", "שֶׁלְּמַעֲלָן", "בָּטֵל", "אַף", "שֶׁלְּמַטָּן", "בָּטֵל."]) ∧
    ((u = true → l = true) ↔ (u = false ∨ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases l <;> decide

theorem consequence (u l : Bool) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 18).take 8 = ["אִם", "שֶׁלְּמַטָּן", "לֹא", "בָטֵל", "אַף", "שֶׁלְּמַעֲלָן", "לֹא", "בָטֵל"]) ∧
    ((l = false → u = false) ↔ (u = true → l = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases l <;> decide

end Talmud.UpperLowerNullified
